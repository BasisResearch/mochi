"""One private, pipelined Lake process for an immutable worker generation."""

from collections import deque
from concurrent.futures import Future
import json
import os
import signal
import subprocess
from threading import Lock, Thread

import driver
from fleet import Lost


class Lake:
    def __init__(self, root, options, slots):
        self.lock = Lock()
        self.commands = Lock()
        self.pending = {}
        self.counter = 0
        self.error = None
        self.ready = Future()
        self.diagnostics = deque(maxlen=32)
        cmd, env = driver.session_command(root, options)
        self.proc = subprocess.Popen(cmd, cwd=root, env=dict(env, LEAN_NUM_THREADS=str(slots)),
                                     start_new_session=True, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     text=True, encoding="utf8", errors="replace")
        self.reader = Thread(target=self.read, daemon=True)
        self.reader.start()

    def fail(self, exc):
        with self.lock:
            if self.error is not None:
                return
            self.error = exc
            if not self.ready.done():
                self.ready.set_exception(exc)
            for waiter in self.pending.values():
                waiter.set_exception(exc)
            self.pending.clear()

    def read(self):
        try:
            for line in self.proc.stdout:
                if not line.startswith("MOCHI_LAKE "):
                    with self.lock:
                        self.diagnostics.append(line[-512:])
                    continue
                msg = line.split()
                with self.lock:
                    if msg == ["MOCHI_LAKE", "ready"] and not self.ready.done():
                        self.ready.set_result(None)
                        continue
                    if (len(msg) != 3 or msg[1] not in ("ok", "failed") or
                            not msg[2].isdecimal() or int(msg[2]) not in self.pending):
                        raise ValueError("unexpected Lake reply: " + line[:120])
                    waiter = self.pending.pop(int(msg[2]))
                    if msg[1] == "ok":
                        waiter.set_result(None)
                    else:
                        waiter.set_exception(RuntimeError("Lake job failed: " + "".join(self.diagnostics)))
        except Exception as exc:
            self.fail(Lost(f"Lake reader: {exc}"))
        finally:
            self.fail(Lost("Lake process exited: " + "".join(self.diagnostics)))
            self.proc.stdout.close()

    def submit(self, targets):
        # Never wait for a child while holding the reply lock. Lake must
        # see the command and complete its trace before this future resolves.
        with self.commands:
            with self.lock:
                if self.error:
                    raise self.error
                self.counter += 1
                number = self.counter
                result = self.pending[number] = Future()
            try:
                self.proc.stdin.write(json.dumps([number, targets]) + "\n")
                self.proc.stdin.flush()
            except OSError as exc:
                self.fail(Lost(f"Lake stdin: {exc}"))
            return result

    def abort(self):
        self.fail(Lost("worker generation lost"))
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    def close(self):
        try:
            self.proc.stdin.close()
        except OSError:
            pass
        try:
            self.proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            self.abort()
            self.proc.wait()
        self.reader.join(timeout=5)
        # Lake's monitor may only print the failing compiler command at EOF.
        if self.proc.returncode:
            with self.lock:
                return "".join(self.diagnostics)
