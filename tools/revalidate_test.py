#!/usr/bin/env python3
"""Tests for tools/revalidate.py. Private temporary workspaces, no build, no network.

    python3 -B tools/revalidate_test.py

Off Linux the capture is `revalidate_sim`, which logs Python's own opens. To test against
the real one, start `mochi-reads DIR >> LOG` as root and pass both:

    REVALIDATE_TEST_DIR=DIR REVALIDATE_TEST_LOG=LOG python3 -B tools/revalidate_test.py
"""
import contextlib
import io
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
import unittest.mock

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import revalidate as R  # noqa: E402

REAL_DIR, REAL_LOG = os.environ.get("REVALIDATE_TEST_DIR"), os.environ.get("REVALIDATE_TEST_LOG")

# Prints and exits by what it reads: `cat.py FILE...` fails if a file contains "bad".
CAT = "import sys\nsys.exit(any('bad' in open(p).read() for p in sys.argv[1:]))\n"


class Workspace(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="revalidate-", dir=REAL_DIR)
        self.addCleanup(temporary.cleanup)
        self.top = Path(temporary.name).resolve()
        self.ws = self.top / "ws"
        (self.ws / ".mochi").mkdir(parents=True)
        (self.ws / ".mochi/base").write_text("7\n")
        self.log = Path(REAL_LOG) if REAL_LOG else self.top / "log"
        self.sim = {} if REAL_LOG else {"PYTHONPATH": str(TOOLS / "revalidate_sim"),
                                        "REVALIDATE_SIM_LOG": str(self.log), "REVALIDATE_SIM_ROOT": str(self.ws)}
        if not REAL_LOG:
            self.log.write_bytes(R.CAPTURE_HEADER)
        for name, text in {"cat.py": CAT, "a": "1", "b": "2", "docs/c": "3"}.items():
            self.write(name, text)
        self.checks = [self.check("a", "cat.py", "a"), self.check("b", "cat.py", "b"),
                       self.check("ab", "cat.py", "a", "b")]
        self.settle()

    def settle(self):
        """Get past the window in which a file's ctime is too recent to trust."""
        time.sleep(2 * R.RACY_NS / 1e9)

    def write(self, name, text):
        path = self.ws / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def check(self, name, *args, **fields):
        return {"name": name, "argv": [sys.executable, *args], "env": self.sim, "hermetic": True, **fields}

    def call(self, command, *extra, refresh="none", code=None):
        log = [] if "--no-log" in extra else ["--log", str(self.log)]
        env = {k: v for k, v in os.environ.items() if k != "MOCHI_READS_LOG"}
        done = subprocess.run([sys.executable, "-B", str(TOOLS / "revalidate.py"), command, str(self.ws),
                               "--suite", self.suite(), "--refresh", str(refresh), *log],
                              env={**env, **self.sim}, capture_output=True, text=True, timeout=60)
        self.assertIn(done.returncode, (0, 1, 4), done.stderr)
        if code is not None:
            self.assertEqual(done.returncode, code, done.stdout + done.stderr)
        return json.loads(done.stdout)

    def suite(self):
        path = self.top / "suite.json"
        path.write_text(json.dumps({"checks": self.checks}))
        return str(path)

    def main(self, command, refresh="none"):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), simulated(self):
            R.main([command, str(self.ws), "--suite", self.suite(), "--refresh", str(refresh), "--log", str(self.log)])
        return json.loads(out.getvalue())

    def due(self, **options):
        return [r["name"] for r in self.main("plan", **options)["rerun"]]

    def record(self):
        out = self.call("run", code=0)
        self.assertEqual([r["evidence"] for r in out["runs"]], ["recorded"] * len(out["runs"]), out)
        return out


class Selection(Workspace):
    def test_only_checks_whose_inputs_changed(self):
        self.assertEqual(self.due(), ["a", "b", "ab"])
        self.record()
        self.assertEqual(self.due(), [])
        self.write("docs/c", "changed")
        self.assertEqual(self.due(), [])
        self.write("a", "changed")
        self.assertEqual(self.due(), ["a", "ab"])
        self.settle()
        out = self.call("run", code=0)
        self.assertEqual([r["op"] for r in out["runs"]], ["a", "ab"])
        self.assertEqual(out["reused"], ["b"])
        self.assertEqual(self.due(), [])

    def test_content_not_time_decides(self):
        self.record()
        self.write("a", "changed")
        self.write("a", "1")
        self.assertEqual(self.due(), [])

    def test_the_check_script_is_an_input(self):
        self.record()
        self.write("cat.py", CAT + "#\n")
        self.assertEqual(self.due(), ["a", "b", "ab"])

    def test_measures(self):
        for measured in self.record()["runs"]:
            self.assertGreater(measured["elapsed_ms"], 0)
            self.assertGreater(measured["peak_mb"], 1)
            self.assertEqual(measured["exit"], 0)

    def test_changed_paths_rerun_everything(self):
        # A failed lookup or an existence test is not in the log, so any of these may matter.
        def add(): self.write("new", "")
        def remove(): (self.ws / "docs/c").unlink()
        def executable(): (self.ws / "b").chmod(0o755)
        def link(): (self.ws / "link").symlink_to("a")
        def directory(): (self.ws / "empty").mkdir()
        for step in (add, remove, executable, link, directory):
            with self.subTest(step.__name__):
                self.settle()
                self.record()
                step()
                self.assertEqual(self.due(), ["a", "b", "ab"])


class FailClosed(Workspace):
    everything = ["a", "b", "ab"]

    def unrecorded(self, reason, code=0):
        out = self.call("run", code=code)
        self.assertIn(reason, out["runs"][0]["evidence"])
        self.assertEqual(self.due(), [c["name"] for c in self.checks])

    def test_no_capture(self):
        out = self.call("run", "--no-log", code=0)
        self.assertEqual({r["evidence"] for r in out["runs"]}, {"no read capture"})
        self.assertEqual(self.due(), self.everything)

    @unittest.skipIf(REAL_LOG, "needs a log of its own")
    def test_capture_that_hides_losses(self):
        self.log.write_bytes(b"")
        self.unrecorded("lost events")

    @unittest.skipIf(REAL_LOG, "needs a log of its own")
    def test_lost_events(self):
        self.write("lose.py", "import os\nopen(os.environ['REVALIDATE_SIM_LOG'], 'a').write('lost\\n')\n")
        self.checks = [self.check("x", "lose.py")]
        self.settle()
        self.unrecorded("lost events")

    def test_damaged_evidence(self):
        self.record()
        saved = self.ws / ".mochi/revalidate.json"
        good = json.loads(saved.read_text())
        for text in ("", "{", "[]", '{"schema": 0, "checks": {}}', '{"schema": 1, "checks": []}'):
            saved.write_text(text)
            self.assertEqual(self.due(), self.everything)
        for damage in ({"reads": None}, {"key": None}, {"names": None}, {"reads": {"gone": "0"}}, {"reads": {"a": None}}):
            record = {**good["checks"]["a"], **damage}
            saved.write_text(json.dumps({**good, "checks": {**good["checks"], "a": record}}))
            self.assertEqual(self.due(), ["a"], damage)

    def test_refresh_report(self):
        self.record()
        report = self.top / "refresh.json"
        report.write_text(json.dumps({"ok": True, "from": 3, "base": 7, "exit": 0}))
        self.assertEqual(self.due(refresh=report), [])
        for bad in ({"ok": False, "base": 7, "exit": 4}, {"ok": True, "base": 8, "exit": 0},
                    {"ok": True, "exit": 0}, {"ok": True, "base": 7, "exit": 3}, []):
            report.write_text(json.dumps(bad))
            self.assertEqual(self.due(refresh=report), self.everything, bad)
        self.assertEqual(self.due(refresh=self.top / "absent"), self.everything)

    def test_identity(self):
        self.record()
        for change in ({"argv": [sys.executable, "cat.py", "a", "a"]}, {"env": {**self.sim, "X": "1"}},
                       {"hermetic": False}, {"hermetic": "true"}):
            original, self.checks[0] = self.checks[0], {**self.checks[0], **change}
            self.assertEqual(self.due(), ["a"], change)
            self.checks[0] = original

    def test_failures_are_not_evidence(self):
        self.write("a", "bad")
        self.settle()
        out = self.call("run", code=1)
        self.assertEqual([r["exit"] for r in out["runs"]], [1, 0, 1])
        self.assertEqual(self.due(), ["a", "ab"])

    def test_missing_program(self):
        self.checks = [{"name": "x", "argv": ["no-such-program"], "hermetic": True}]
        self.assertEqual(self.call("run", code=1)["runs"][0]["exit"], 127)
        self.assertEqual(self.due(), ["x"])

    def test_undeclared(self):
        self.checks = [{k: v for k, v in self.checks[0].items() if k != "hermetic"}]
        self.unrecorded("not declared hermetic")

    def test_lake_outputs(self):
        self.write("spec/.lake/build/bin/tool", "1")
        self.checks = [self.check("x", "cat.py", "spec/.lake/build/bin/tool")]
        self.unrecorded("Lake")

    def test_internals(self):
        self.checks = [self.check("x", "cat.py", ".mochi/base")]
        self.unrecorded("internals")

    def test_check_writes_its_input(self):
        self.write("w.py", "open('a', 'w').write('1')\n")
        self.checks = [self.check("x", "w.py")]
        self.settle()
        self.unrecorded("may have changed")

    def test_check_adds_a_file(self):
        self.write("w.py", "open('out', 'w').close()\n")
        self.checks = [self.check("x", "w.py")]
        self.settle()
        out = self.call("run", code=0)
        self.assertIn("paths changed", out["runs"][0]["evidence"])

    def test_recent_write(self):
        self.write("a", "1")
        os.utime(self.ws / "a", ns=(0, 0))         # ctime still tells
        self.checks = [self.check("x", "cat.py", "a")]
        before = R.RACY_NS
        try:
            R.RACY_NS = 60 * 10**9                 # so that a slow start cannot hide the write
            self.assertIn("may have changed", self.main("run")["runs"][0]["evidence"])
        finally:
            R.RACY_NS = before
        self.assertEqual(self.due(), ["x"])

    def test_process_left_running(self):
        self.write("bg.py", "import subprocess, sys\nsubprocess.Popen([sys.executable, '-c', "
                            "'import time; time.sleep(3)'], stdout=2, env={})\n")
        self.checks = [self.check("x", "bg.py")]
        self.settle()
        self.unrecorded("still running")

    def test_links_out(self):
        self.record()
        (self.top / "outside").write_text("")
        (self.ws / "out").symlink_to(self.top / "outside")
        self.assertIn("link out", self.call("plan", code=4)["rerun"][0]["reason"])
        (self.ws / "out").unlink()
        self.assertEqual(self.due(), [])
        (self.ws / ".lake/packages").mkdir(parents=True)
        (self.ws / ".lake/packages/p").symlink_to(self.top)
        self.assertEqual(self.due(), self.everything)     # a new .lake is a new path

    def test_links_deep_in_lake(self):
        (self.ws / "spec/.lake/build/bin").mkdir(parents=True)
        (self.ws / "spec/.lake/build/bin/tool").symlink_to(self.top / "outside")
        self.unrecorded("link in Lake's directory")

    def test_path_moved_and_put_back_during_the_check(self):
        self.write("mv.py", "import os\nos.rename('b', 'c'); os.rename('c', 'b')\n")
        self.checks = [self.check("x", "mv.py")]
        self.settle()
        self.unrecorded("paths changed")

    def test_dead_capture_is_waited_for_once(self):
        with unittest.mock.patch.object(R, "BARRIER_SECONDS", 0.3), contextlib.redirect_stdout(io.StringIO()) as out:
            R.main(["run", str(self.ws), "--suite", self.suite(), "--refresh", "none", "--log", str(self.log)])
        self.assertEqual([r["evidence"] for r in json.loads(out.getvalue())["runs"]],
                         ["the capture never logged the barrier"] + ["no read capture"] * 2)

    def test_unusable_suites(self):
        for fields in ({"argv": ["a\0"]}, {"argv": ["\udcff"]}, {"env": {"A=B": ""}}, {"env": {"A": "\0"}}, {"argv": []}):
            self.checks = [self.check("x", "cat.py", **fields)]
            with self.assertRaises(SystemExit) as stop, contextlib.redirect_stderr(io.StringIO()):
                self.main("plan")
            self.assertEqual(stop.exception.code, 2)

    def test_evidence_that_cannot_be_saved(self):
        (self.ws / ".mochi/revalidate.json").mkdir()
        self.assertEqual(self.call("run", code=0)["exit"], 0)
        self.assertEqual(self.due(), self.everything)

    def test_check_that_writes_anothers_input(self):
        # "b" is to be reused when planned, but "w" then changes what it read.
        self.write("w.py", "import sys\nif open('a').read() == 'go': open('b', 'w').write('bad')\n")
        self.checks = [self.checks[1], self.check("w", "w.py")]
        self.settle()
        self.record()
        self.write("a", "go")
        out = self.call("run", code=1)
        self.assertEqual([(r["op"], r["exit"]) for r in out["runs"]], [("w", 0), ("b", 1)])


@contextlib.contextmanager
def simulated(case):
    """The simulated capture's lines for this process's own barrier opens."""
    if REAL_LOG:
        yield
        return
    original = R.Capture.barrier

    def barrier(self):
        real_open = open

        def logged(path, mode):
            handle = real_open(path, mode)
            with real_open(case.log, "ab") as log:
                log.write(os.fsencode(f"{os.getpid()} o f {path}\n"))
            return handle
        R.open = logged
        try:
            return original(self)
        finally:
            del R.open
    R.Capture.barrier = barrier
    try:
        yield
    finally:
        R.Capture.barrier = original


class LogLines(unittest.TestCase):
    def reads(self, *lines):
        capture = object.__new__(R.Capture)
        capture.root, capture.marks = "/w", {".mochi/.revalidate-1-1"}
        return capture.reads({os.fsencode(line) for line in lines})

    def test_reads(self):
        self.assertEqual(self.reads("1 o f /w/a b", "2 r f /w/d/c", "1 o d /w/d", "1 o f /wx/y", "1 o f /etc/p",
                                    "1 o f /w/.mochi/.revalidate-1-1"), {"a b", "d/c"})

    def test_cached_python_reads_its_source(self):
        self.assertEqual(self.reads("1 o f /w/d/__pycache__/m.cpython-314.opt-1.pyc"),
                         {"d/__pycache__/m.cpython-314.opt-1.pyc", "d/m.py"})
        self.assertEqual(self.reads("1 o f /w/m.pyc"), {"m.pyc", "m.py"})

    def test_unreadable(self):
        for line in ("", "x o f /w/a", "1 q f /w/a", "1 o z /w/a", "1 o f", "1 o f /w/.git/HEAD",
                     "1 o f /w/.mochi/base", "1 o f /w/s/.lake/x", "1 o f /w/\udcff"):
            with self.subTest(line), self.assertRaises(R.Incomplete):
                self.reads("1 o f /w/ok", line)


class CaptureProgram(unittest.TestCase):
    """The real mochi-reads.c, built against a stub kernel that delivers four events."""

    @unittest.skipUnless(shutil.which("cc"), "needs a C compiler")
    def test_reports_losses(self):
        with tempfile.TemporaryDirectory() as directory:
            root = os.path.realpath(directory)
            subprocess.run(["cc", "-Wall", "-Werror", "-I", TOOLS / "revalidate_sim/stub", "-o", root + "/reads",
                            TOOLS / "linux/mochi-reads.c"], check=True)
            done = subprocess.run([root + "/reads", root], env={"STUB_ROOT": root}, capture_output=True, check=True)
        self.assertEqual(done.stdout, R.CAPTURE_HEADER +
                         f"7 o f {root}/file\nlost\n7 r d {root}/dir\nlost\n".encode())


class RandomTrees(unittest.TestCase):
    """Random checks and edits. A reused check must give the result it gave before.

    A check reads some files, then either tests whether a path exists or lists the names,
    and neither of those is in its evidence. The mutant that ignores the tree's names must
    be caught, or the trial is too weak.
    """
    FILES = ["a", "b", "c", "d/e", "d/f"]

    def trial(self, rng, root, ignore_names):
        for name in self.FILES:
            path = Path(root, name)
            path.parent.mkdir(exist_ok=True)
            path.unlink(missing_ok=True)
            if rng.random() < 0.8:
                path.write_text(str(rng.randrange(3)))

        def outcome(check):
            reads, probe = check
            present = [n for n in self.FILES if Path(root, n).exists()]
            return [Path(root, n).read_text() if n in present else None for n in reads], \
                present if probe == "list" else probe in present

        tree = R.Tree(root)
        checks = [(rng.sample(self.FILES, rng.randrange(4)), rng.choice(self.FILES + ["list"])) for _ in range(4)]
        before = [outcome(c) for c in checks]
        records = [dict(key="k", names=tree.names, reads={n: tree.hash(n) for n in c[0] if n in tree.files})
                   for c in checks]
        for name in rng.sample(self.FILES, rng.randrange(3)):
            path = Path(root, name)
            if path.exists() and rng.random() < 0.3:
                path.unlink()
            else:
                path.write_text(str(rng.randrange(3)))
        tree = R.Tree(root)
        wrong = reused = 0
        for check, record, was in zip(checks, records, before):
            if ignore_names:
                record["names"] = tree.names
            try:
                reason = R.reason_to_run({"hermetic": True}, record, "k", tree)
            except R.Incomplete as error:
                reason = str(error)
            if reason is None:
                reused += 1
                wrong += outcome(check) != was
            elif reason.startswith("changed"):
                # Minimal for this evidence: some recorded input really differs.
                self.assertTrue(any(tree.hash(n) != h for n, h in record["reads"].items()))
        return wrong, reused

    def test_reuse_is_sound(self):
        for mutant in (False, True):
            rng = random.Random(1)
            with tempfile.TemporaryDirectory() as root:
                root = os.path.realpath(root)
                results = [self.trial(rng, root, mutant) for _ in range(400)]
            wrong, reused = map(sum, zip(*results))
            self.assertGreater(reused, 100)
            if mutant:
                self.assertGreater(wrong, 0)
            else:
                self.assertEqual(wrong, 0)


if __name__ == "__main__":
    unittest.main()
