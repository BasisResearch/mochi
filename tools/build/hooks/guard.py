"""Static shell guard for Claude Code and Codex. No profile installation."""
import json
import os
from pathlib import Path
import shlex
import sys

MESSAGE = 'In a Mochi workspace use mochi build [TARGET ...]. Direct Lake builds are blocked.'
TOOLS = {'Bash', 'exec_command', 'shell', 'shell_command'}


def workspace(cwd):
    p = Path(cwd).resolve()
    return next((d for d in (p, *p.parents) if (d/'.mochi/base').is_file()), None)


def segments(command):
    lex = shlex.shlex(command.replace('\\\n', ''), posix=True, punctuation_chars=';&|()\n')
    lex.whitespace = ' \t\r'
    lex.wordchars += "+:@$%"
    part = []
    for word in lex:
        if word and all(c in ';&|()\n' for c in word):
            if part:
                yield part
            part = []
        else:
            part.append(word)
    if part:
        yield part


def scan(command, cwd, depth=0):
    if depth > 6:
        return
    for args in segments(command):
        here = cwd
        base = cwd
        while args:
            word = args.pop(0)
            exe = os.path.basename(word)
            if exe == 'env' and args and args[0] in ('-C', '--chdir') and len(args) > 1:
                args.pop(0)
                base = (base/args.pop(0)).resolve()
                here = base
                continue
            if exe in ('timeout', 'gtimeout') and args:
                while args and args[0].startswith('-'):
                    flag = args.pop(0)
                    if flag in ('-k', '-s') and args:
                        args.pop(0)
                if args:
                    args.pop(0)
                continue
            if '=' in word or exe in ('if', 'then', 'else', 'do', '!', 'time', 'command',
                                     'exec', 'env', 'nice', 'sudo', 'nohup', 'builtin'):
                continue
            if exe.startswith('-'):
                if exe in ('-u', '-n', '--unset') and args:
                    args.pop(0)
                continue
            if exe in ('cd', 'pushd') and args:
                cwd = (cwd/Path(args[-1]).expanduser()).resolve()
            if exe in ('bash', 'sh', 'zsh', 'fish', 'dash', 'ksh'):
                for i, opt in enumerate(args[:-1]):
                    if opt.startswith('-') and 'c' in opt:
                        yield from scan(args[i+1], base, depth+1)
                        break
            if exe == 'eval':
                yield from scan(' '.join(args), base, depth+1)
            if exe in ('lake', 'mochi'):
                while args:
                    arg = args.pop(0)
                    if arg in ('-d', '--dir') and args:
                        here = base/args.pop(0)
                    elif arg.startswith(('-d=', '--dir=')):
                        here = base/arg.split('=', 1)[1]
                    elif arg in ('-K', '-f', '--file', '--packages', '--log-level') and args:
                        args.pop(0)
                    elif not arg.startswith(('-', '+')):
                        ws = workspace(here)
                        if ws and (arg == 'build' or (arg == 'env' and exe == 'lake')):
                            yield ws, exe
                        break
            break


def calls(name, entry, cwd):
    if name not in TOOLS:
        return
    cmd = entry.get('command', entry.get('cmd', ''))
    if isinstance(cmd, list):
        cmd = shlex.join(cmd)
    try:
        yield from scan(cmd, cwd/(entry.get('workdir') or entry.get('cwd') or '.'))
    except (ValueError, OSError, RuntimeError):
        return


def pending(path, cwd):
    outstanding = set()
    with open(path, encoding='utf-8', errors='replace') as stream:
        for line in stream:
            try:
                event = json.loads(line)
                payload = event.get('payload', {})
                if payload.get('type') == 'function_call':
                    entries = [(payload['name'], json.loads(payload['arguments']))]
                else:
                    entries = [(part['name'], part['input'])
                               for part in event.get('message', {}).get('content', [])
                               if isinstance(part, dict) and part.get('type') == 'tool_use']
                for name, entry in entries:
                    for ws, exe in calls(name, entry, cwd):
                        if exe == 'lake':
                            outstanding.add(ws)
                        else:
                            outstanding.discard(ws)
            except (ValueError, TypeError, KeyError, AttributeError):
                continue
    return outstanding


def main(e):
    cwd = Path(e.get('cwd') or os.getcwd())
    if e.get('hook_event_name') == 'PreToolUse':
        if any(exe == 'lake' for _, exe in calls(e.get('tool_name'), e.get('tool_input', {}), cwd)):
            return dict(hookSpecificOutput=dict(hookEventName='PreToolUse',
                                                permissionDecision='deny',
                                                permissionDecisionReason=MESSAGE))
    if e.get('hook_event_name') == 'Stop' and not e.get('stop_hook_active'):
        path = e.get('transcript_path')
        if path and Path(path).is_file() and pending(path, cwd):
            return dict(decision='block', reason=MESSAGE)


if __name__ == '__main__':
    print(json.dumps(main(json.load(sys.stdin)) or {}))
