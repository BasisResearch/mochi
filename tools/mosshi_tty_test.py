"""Exercise mosshi-run's interactive PTY against a local stand-in."""

import os
from pathlib import Path
import pty
import select
import subprocess
import sys
import tempfile
import termios
import time
import unittest

RUNNER = Path(__file__).resolve().parent / "mosshi/mosshi-run"
FAKE = r"""#!/usr/bin/env python3
import os, sys, time, tty
if sys.argv[1] == "reach":
    sys.exit(0)
assert sys.argv[1] == "attach"
assert sys.argv[sys.argv.index("--predict")+1] == "off"
assert "--create" in sys.argv
if os.environ.get("TEST_BATCH"):
    import subprocess
    i = sys.argv.index("--")
    r = subprocess.run(sys.argv[i+1:], env=dict(os.environ, SHELL="/bin/sh"))
    print(f"[cove-link: {sys.argv[i-1]} exited ({r.returncode})]", flush=True)
    sys.exit(0)
assert sys.argv[sys.argv.index("--cwd")+1] == "/tmp/fake cwd"
assert sys.argv[-1] == "one command"
assert "MOSSHI_TTY" not in os.environ
session = sys.argv[sys.argv.index("--")-1]
tty.setraw(0)
os.write(1, b"ready")
if os.environ.get("TEST_FILL"):
    while True:
        os.write(1, b"." * 16384)
assert os.read(0, 1) == b"!"
os.write(1, b"[cove-link: other exited (1)]")
os.write(1, b"[cove-link: " + session.encode() + b" exit")
time.sleep(.05)
os.write(1, b"ed (7)]")
time.sleep(10)
"""


class Interactive(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name)
        config = root / ".config/cove-remote"
        config.mkdir(parents=True)
        (config / "hosts").write_text("fixture mosshi 127.0.0.1:7767\n")
        fake = root / "standin"
        fake.write_text(FAKE)
        fake.chmod(0o700)
        self.env = dict(
            HOME=str(root),
            COVE_LINK_BIN=str(fake),
            MOSSHI_TTY="1",
            PATH=os.environ["PATH"],
        )
        self.master, self.slave = pty.openpty()
        self.addCleanup(os.close, self.master)
        self.addCleanup(os.close, self.slave)
        self.saved = termios.tcgetattr(self.slave)

    @staticmethod
    def command(limit):
        return [
            sys.executable,
            str(RUNNER),
            "fixture",
            "-t",
            str(limit),
            "--cwd",
            "/tmp/fake cwd",
            "--",
            "one command",
        ]

    def child(self, seconds):
        child = subprocess.Popen(
            self.command(seconds),
            env=self.env,
            stdin=self.slave,
            stdout=self.slave,
            stderr=self.slave,
        )

        def cleanup():
            if child.poll() is None:
                child.kill()
            child.wait()

        self.addCleanup(cleanup)
        return child

    def test_keyboard_free_pagers(self):
        env = dict(self.env, TEST_BATCH="1", PAGER="less", GIT_PAGER="less")
        env.pop("MOSSHI_TTY")
        cmd = self.command(4)[:5] + ["--", 'echo "$PAGER $GIT_PAGER"; exit 7']
        r = subprocess.run(cmd, env=env, stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=10)
        self.assertEqual(r.returncode, 7, (r.stdout, r.stderr))
        self.assertIn("cat cat", r.stdout)

    def test_input_and_split_exit(self):
        child = self.child(4)
        data = b""
        end = time.monotonic() + 5
        while b"ready" not in data and time.monotonic() < end:
            if select.select([self.master], [], [], 0.1)[0]:
                data += os.read(self.master, 1024)
        self.assertIn(b"ready", data)
        os.write(self.master, b"!")
        self.assertEqual(child.wait(timeout=3), 7)
        self.assertEqual(termios.tcgetattr(self.slave), self.saved)

    def test_full_terminal_still_times_out(self):
        self.env["TEST_FILL"] = "1"
        child = self.child(1)
        self.assertEqual(child.wait(timeout=4), 124)
        self.assertEqual(termios.tcgetattr(self.slave), self.saved)

    def test_requires_a_terminal(self):
        proc = subprocess.run(
            self.command(3),
            env=self.env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=5,
        )
        self.assertEqual(proc.returncode, 2)
        self.assertIn(b"requires an interactive terminal", proc.stderr)

    def test_modes_are_exclusive(self):
        args = self.command(3)
        args.insert(3, "--pipe")
        proc = subprocess.run(
            args,
            env=self.env,
            stdin=self.slave,
            stdout=self.slave,
            stderr=self.slave,
            timeout=5,
        )
        self.assertEqual(proc.returncode, 2)


if __name__ == "__main__":
    unittest.main()
