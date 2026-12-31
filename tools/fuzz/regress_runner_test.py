#!/usr/bin/env python3
"""Exercise the gate's exit policy and build boundary with isolated fixtures."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

RUNNER = Path(__file__).resolve().parent / "regress/run_all.sh"


class RunnerTest(unittest.TestCase):
    def run_case(self, scripts, known="", build_code=0, missing_bug=False):
        with tempfile.TemporaryDirectory(prefix="fuzz gate test ") as tmp:
            root = Path(tmp)
            cases = root / "tools/fuzz/regress"
            bins = root / "spec/.lake/build/bin"
            shim = root / "shim"
            for p in (cases, bins, shim, root / "coord/tasks"):
                p.mkdir(parents=True)
            shutil.copy2(RUNNER, cases / "run_all.sh")
            (cases / "known-failing.tsv").write_text(known)
            for name, body in scripts.items():
                (cases / name).write_text("#!/bin/sh\n" + body + "\n")
            if not missing_bug:
                (root / "coord/tasks/C27-test.json").write_text("[]\n")
            # Existing binaries must never excuse a failed fresh build.
            for name in ("mochi", "mochid", "leanfacts"):
                p = bins / name
                p.write_text("#!/bin/sh\nexit 0\n")
                p.chmod(0o755)
            lake = shim / "lake"
            lake.write_text('#!/bin/sh\n[ "$LEAN_NUM_THREADS" = 6 ] || exit 98\n'
                            'printf "%s\\n" "$*" >>"$RG_TEST_BUILD_LOG"\n'
                            f'exit {build_code}\n')
            lake.chmod(0o755)
            env = dict(os.environ, PATH=str(shim) + os.pathsep + os.environ["PATH"],
                       RG_TEST_ROOT=str(root), RG_TEST_BUILD_LOG=str(root / "build.log"),
                       MOCHI_REMOTE="https://example.invalid", MOCHI_TOKEN="fixture-only")
            r = subprocess.run(["sh", str(cases / "run_all.sh")], env=env,
                               capture_output=True, text=True, timeout=10)
            built = (root / "build.log").read_text() if (root / "build.log").exists() else ""
            return r.returncode, r.stdout + r.stderr, built

    def test_fresh_build_binary_arguments_and_clean_environment(self):
        code, out, built = self.run_case({"new.sh": '''
test -f "$RG_TEST_BUILD_LOG" || exit 2
test "$1" = "$RG_TEST_ROOT/spec/.lake/build/bin/mochi" || exit 3
test "$2" = "$RG_TEST_ROOT/spec/.lake/build/bin/mochid" || exit 4
test "${MOCHI_REMOTE+x}${MOCHI_TOKEN+x}" = "" || exit 5
''', "later.sh": "exit 0"})
        self.assertEqual(code, 0, out)
        self.assertEqual(built, "build mochi mochid leanfacts\nbuild\n")
        self.assertIn("2 passed, 0 still failing as expected, 0 failed", out)

    def test_expected_failure(self):
        code, out, _ = self.run_case({"bug.sh": 'echo "REPRODUCED: bug"; exit 1'},
                                     "bug.sh C27-test\n")
        self.assertEqual(code, 0, out)
        self.assertIn("still failing as expected: bug.sh (C27-test)", out)

    def test_known_pass_is_failure(self):
        code, out, _ = self.run_case({"bug.sh": "exit 0"}, "bug.sh C27-test\n")
        self.assertNotEqual(code, 0)
        self.assertIn("known regression now PASSES", out)

    def test_unknown_failure_does_not_skip_later_cases(self):
        code, out, _ = self.run_case({"a.sh": "exit 1", "z.sh": "exit 0"})
        self.assertNotEqual(code, 0)
        self.assertIn("unexpected regression failure", out)
        self.assertIn("PASS: z.sh", out)

    def test_setup_error_is_not_a_known_bug(self):
        for body in ('echo "FAIL: no daemon"; exit 1',
                     'echo "REPRODUCED: not the expected exit"; exit 127'):
            with self.subTest(body=body):
                code, out, _ = self.run_case({"bug.sh": body}, "bug.sh C27-test\n")
                self.assertNotEqual(code, 0)
                self.assertIn("did not reproduce its bug", out)

    def test_build_failure_cannot_use_stale_binaries(self):
        code, out, _ = self.run_case({"new.sh": "echo SHOULD-NOT-RUN"}, build_code=7)
        self.assertNotEqual(code, 0)
        self.assertIn("binaries did not build", out)
        self.assertNotIn("SHOULD-NOT-RUN", out)

    def test_manifest_errors_fail_before_build(self):
        for known, missing in (("gone.sh C27-test\n", False),
                               ("bug.sh C27-test\nbug.sh C27-test\n", False),
                               ("../bug.sh C27-test\n", False),
                               ("run_all.sh C27-test\n", False),
                               ("bug.sh C27-test\n", True)):
            with self.subTest(known=known, missing=missing):
                code, out, built = self.run_case({"bug.sh": "exit 0"}, known, missing_bug=missing)
                self.assertNotEqual(code, 0, out)
                self.assertEqual(built, "")

    def test_empty_suite_is_failure(self):
        code, out, _ = self.run_case({})
        self.assertNotEqual(code, 0)
        self.assertIn("no regression scripts found", out)


if __name__ == "__main__":
    unittest.main()
