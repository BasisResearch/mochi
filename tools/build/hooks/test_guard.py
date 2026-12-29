import json
import os
from pathlib import Path
import subprocess
import tempfile

hooks = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as scratch:
    home = Path(scratch)
    root = home/'ws/project'
    (root/'.mochi').mkdir(parents=True)
    (root/'.mochi/base').touch()
    package = root/'spec'
    package.mkdir()
    transcript = home/'session.jsonl'
    for app, file in [('.claude', 'settings.json'), ('.codex', 'hooks.json')]:
        profile = home/app/file
        profile.parent.mkdir()
        profile.write_bytes((hooks/'profile.json').read_bytes())
        def invoke(event, cwd=package, **kw):
            command = json.loads(profile.read_text())['hooks'][event][0]['hooks'][0]['command']
            payload = json.dumps(dict(hook_event_name=event, cwd=str(cwd),
                                      transcript_path=str(transcript), **kw))
            return json.loads(subprocess.check_output(command, shell=True, input=payload,
                              text=True, cwd=cwd, env=dict(os.environ, HOME=scratch,
                              CODEX_HOME=str(home/'.codex'), MOCHI_HOOK_DIR=str(hooks))))

        def check(cmd, block, cwd=package):
            reply = invoke('PreToolUse', cwd, tool_name='Bash', tool_input=dict(command=cmd))
            assert (reply.get('hookSpecificOutput', {}).get('permissionDecision') == 'deny') == block, cmd
        for cmd in ['lake build', 'env F=1 /opt/bin/lake +stable -K x=y build Foo',
                    'lake env lean F.lean', 'true && lake build', 'bash -lc "lake build"',
                    'echo ok\nlake build', 'nice -n 5 lake build', 'timeout 10 lake build',
                    'eval "lake build"', 'X=/my/path lake env lean', 'echo $(lake build)']:
            check(cmd, True)
        for cmd in ['mochi build', 'echo "lake build"', 'rg "lake env"', 'lake --version',
                    'cd / && lake build']:
            check(cmd, False)
        check('lake build', False, home)
        check('cd ws/project && lake build', True, home)
        check('env -C ws/project lake build', True, home)
        assert invoke('PreToolUse', home, tool_name='exec_command',
                      tool_input=dict(cmd='lake build', workdir=str(package)))['hookSpecificOutput']['permissionDecision'] == 'deny'
        check('lake -d ws/project build', True, home)
        def record(cmd):
            if app == '.claude':
                return dict(message=dict(content=[dict(type='tool_use', name='Bash',
                                                        input=dict(command=cmd))]))
            return dict(payload=dict(type='function_call', name='exec_command',
                                     arguments=json.dumps(dict(cmd=cmd))))
        transcript.write_text(json.dumps(record('lake env lean A.lean'))+'\n')
        assert invoke('Stop')['decision'] == 'block'
        assert not invoke('Stop', stop_hook_active=True)
        with transcript.open('a') as stream:
            print(json.dumps(record('mochi build A')), file=stream)
        assert not invoke('Stop')
        print(app, 'sandbox profile passed')
