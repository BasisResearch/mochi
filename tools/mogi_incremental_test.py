#!/usr/bin/env python3
"""Private-store regressions for incremental import and its exact-log race guard."""
import hashlib
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import mogi_incremental as importer


MOCHI = Path(sys.argv[1] if len(sys.argv) > 1 else
             Path(__file__).resolve().parents[1] / "spec/.lake/build/bin/mochi").resolve()
sys.argv = sys.argv[:1]


class ImportTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="mogi-incremental-test-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.repo = self.root / "git"
        self.repo.mkdir()
        self.env = importer.clean_env()
        self.env.update(GIT_AUTHOR_NAME="Kiran Gopinathan", GIT_AUTHOR_EMAIL="kiran@basis.ai",
                        GIT_COMMITTER_NAME="Kiran Gopinathan", GIT_COMMITTER_EMAIL="kiran@basis.ai")
        self.git("init", "-q")
        (self.repo / "plain").write_bytes(b"first\n")
        (self.repo / "switch").write_bytes(b"file before directory\n")
        self.commit("base")
        self.start = self.git("rev-parse", "HEAD").decode().strip()
        self.store = self.root / "store"
        self.store.mkdir()
        self.cli("init")
        initial = self.root / "initial"
        initial.mkdir()
        importer.materialize(initial, importer.archive(self.repo, self.start))
        self.cli("snapshot", "--agent", "Kiran Gopinathan", "--intent", "seed", str(initial))
        self.base = max(r["id"] for r in json.loads(self.cli("forge", "changes"))["changes"])
        self.stamp = hashlib.sha256((self.store / ".mochi/log").read_bytes()).hexdigest()
        self.initial = self.store_bytes()

    def call(self, argv, cwd, check=True, env=None):
        proc = subprocess.run(argv, cwd=cwd, env=env or self.env, capture_output=True)
        if check and proc.returncode:
            self.fail(f"{argv}: {proc.returncode}: {proc.stdout!r} {proc.stderr!r}")
        return proc

    def git(self, *args):
        return self.call(["git", *args], self.repo).stdout

    def commit(self, subject):
        self.git("add", "-A")
        self.git("commit", "-qm", subject, "--allow-empty")

    def cli(self, *args):
        return self.call([str(MOCHI), *args], self.store).stdout

    def store_bytes(self):
        return tuple((self.store / ".mochi" / x).read_bytes() for x in ("objects", "log"))

    def command(self, *, mochi=MOCHI, record="record.json", tip="HEAD", stamp=None, start=None, loaded=False):
        return [sys.executable, str(Path(importer.__file__).resolve()), "--mochi", str(mochi),
                "--mochid", str(MOCHI.with_name("mochid")), "--store", str(self.store), "--git", str(self.repo), "--from", start or self.start,
                "--to", tip, "--base", str(self.base), "--expect-log-sha256", stamp or self.stamp,
                "--author", "Kiran Gopinathan", "--record", str(self.root / record)] + (
                    ["--no-mapped"] if loaded else [])

    def history(self):
        (self.repo / "plain").chmod(0o755)
        (self.repo / "binary").write_bytes(bytes(range(256)) + b"\0last")
        (self.repo / "dangling").symlink_to("missing")
        (self.repo / "dir-link").symlink_to("directory")
        (self.repo / "empty").touch()
        (self.repo / "café with space").write_bytes(b"utf8 path\n")
        (self.repo / "switch").unlink()
        (self.repo / "switch").mkdir()
        (self.repo / "switch/child").write_bytes(b"directory after file\n")
        self.commit("bits, links, binary and a file-to-directory change")
        (self.repo / "plain").rename(self.repo / "renamed")
        (self.repo / "renamed").chmod(0o644)
        (self.repo / "dangling").unlink()
        (self.repo / "dangling").write_bytes(b"now a regular file\n")
        shutil.rmtree(self.repo / "switch")
        (self.repo / "switch").write_bytes(b"directory back to file\n")
        self.commit("rename, drop executable, link-to-file and directory-to-file")
        self.commit("empty commit is still an ordinary authored landing")
        branch = self.git("symbolic-ref", "--short", "HEAD").decode().strip()
        self.git("checkout", "-qb", "side", self.start)
        (self.repo / "side-content").write_bytes(b"arrives through the merge tree\n")
        self.commit("side commit is not imported separately")
        self.git("checkout", "-q", branch)
        self.git("merge", "--no-ff", "-qm", "first-parent merge includes the side tree", "side")
        return self.git("rev-list", "--first-parent", "--reverse", self.start + "..HEAD").decode().splitlines()

    def test_modes_and_bytes_at_every_commit_both_readers(self):
        commits = self.history()
        for loaded in (False, True):
            with self.subTest(loaded=loaded):
                for name, data in zip(("objects", "log"), self.initial):
                    (self.store / ".mochi" / name).write_bytes(data)
                # Remove derived caches from the prior test's longer history.
                for path in self.store.iterdir():
                    if path.name != ".mochi":
                        if path.is_dir():
                            shutil.rmtree(path)
                        else:
                            path.unlink()
                for path in (self.store / ".mochi").iterdir():
                    if path.name not in ("objects", "log"):
                        if path.is_dir():
                            shutil.rmtree(path)
                        else:
                            path.unlink()
                record = f"record-{loaded}.json"
                proc = self.call(self.command(record=record, loaded=loaded), self.root)
                self.assertIn(b"mismatches 0", proc.stdout)
                evidence = json.loads((self.root / record).read_text())
                self.assertEqual(evidence["status"], "done")
                self.assertEqual([s["git"] for s in evidence["commits"]], commits)
                for index, step in enumerate(evidence["commits"]):
                    self.assertTrue(step["verified"])
                    self.assertTrue(all(r["agent"] == "Kiran Gopinathan" and step["git"] in r["intent"]
                                        for r in step["changes"]))
                    # Independent oracle: Git's tree/blob commands, rather than
                    # the importer's archive parser, against a NEW checkout.
                    name = f"independent-{loaded}-{index}"
                    self.cli("workspace", "new", name, "--base", str(step["final_change"]))
                    root = self.store / "ws" / name
                    listing = self.git("ls-tree", "-r", "-z", step["git"])
                    wanted = {}
                    for line in listing.split(b"\0"):
                        if not line:
                            continue
                        meta, path = line.split(b"\t", 1)
                        mode, kind, obj = meta.decode().split()
                        self.assertEqual(kind, "blob")
                        wanted[path.decode()] = importer.Entry(mode, self.git("cat-file", "blob", obj))
                    self.assertEqual(importer.observed(root), wanted)

    def test_stale_store_refused_before_any_import(self):
        self.history()
        extra = self.root / "extra"
        extra.mkdir()
        (extra / "concurrent").write_text("main moved\n")
        self.cli("snapshot", "--intent", "concurrent", str(extra))
        before = self.store_bytes()
        proc = self.call(self.command(), self.root, check=False)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"store moved", proc.stderr)
        self.assertEqual(self.store_bytes(), before)

    def test_wrong_baseline_tree_refused(self):
        commits = self.history()
        proc = self.call(self.command(start=commits[0]), self.root, check=False)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"checkout differs", proc.stderr)
        self.assertEqual(self.store_bytes(), self.initial)
        self.assertGreater(json.loads((self.root / "record.json").read_text())["mismatches"], 0)

    def wrapper(self, body):
        path = self.root / "mochi-wrapper"
        path.write_text(f"#!{sys.executable}\nimport os,sys,subprocess\nreal={str(MOCHI)!r}\n" + body)
        path.chmod(0o755)
        return path

    def test_transport_is_private_and_local(self):
        self.history()
        wrapper = self.wrapper(
            "a=sys.argv[1:]\n"
            "assert '--remote' in a and a[a.index('--remote')+1].startswith('http://127.0.0.1:')\n"
            "assert os.environ.get('MOCHI_AUTO_UPGRADE')=='0'\n"
            "os.execv(real,[real,*a])\n")
        proc = self.call(self.command(mochi=wrapper), self.root)
        self.assertIn(b"mismatches 0", proc.stdout)
        self.assertFalse((self.store / "ws").exists())

    def test_concurrent_local_writer_cannot_change_the_import_store(self):
        self.history()
        extra = self.root / "extra"
        extra.mkdir()
        (extra / "concurrent").write_text("writer between commands\n")
        marker = self.root / "rival-refused"
        wrapper = self.wrapper(
            "p=subprocess.run([real,*sys.argv[1:]])\n"
            "if p.returncode==0 and sys.argv[1]=='land':\n"
            f" q=subprocess.run([real,'snapshot','--agent','intruder','--intent','concurrent',{str(extra)!r}],cwd={str(self.store)!r},capture_output=True)\n"
            " assert q.returncode!=0, 'rival wrote through the import lock'\n"
            f" open({str(marker)!r},'w').write('refused')\n"
            "sys.exit(p.returncode)\n")
        proc = self.call(self.command(mochi=wrapper), self.root)
        self.assertIn(b"mismatches 0", proc.stdout)
        self.assertEqual(marker.read_text(), "refused")
        evidence = json.loads((self.root / "record.json").read_text())
        self.assertEqual(evidence["status"], "done")
        rows = json.loads(self.cli("forge", "changes"))["changes"]
        self.assertNotIn("intruder", [r["agent"] for r in rows])

    def test_unrepresentable_path_preflight_writes_nothing(self):
        self.history()
        (self.repo / ".mochi").mkdir()
        (self.repo / ".mochi/escape").write_text("reserved\n")
        self.commit("reserved metadata path")
        proc = self.call(self.command(), self.root, check=False)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"cannot be represented", proc.stderr)
        self.assertEqual(self.store_bytes(), self.initial)

    def test_live_store_lock_refuses_without_importing(self):
        self.history()
        with (self.store / ".mochi/lock").open("r+") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            proc = self.call(self.command(), self.root, check=False)
            self.assertNotEqual(proc.returncode, 0)
            self.assertEqual(self.store_bytes(), self.initial)

    def test_pending_writer_refuses_before_daemon_boot(self):
        self.history()
        marker = self.store / ".mochi/dirty"
        marker.write_bytes(b"pending transaction")
        proc = self.call(self.command(), self.root, check=False)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"store needs recovery", proc.stderr)
        self.assertEqual(self.store_bytes(), self.initial)
        self.assertEqual(marker.read_bytes(), b"pending transaction")

    def test_non_first_parent_start_refuses(self):
        self.history()
        side = self.git("rev-parse", "side").decode().strip()
        proc = self.call(self.command(start=side), self.root, check=False)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"not on --to's first-parent chain", proc.stderr)
        self.assertEqual(self.store_bytes(), self.initial)

    def test_author_check_precedes_all_landings(self):
        self.env["GIT_AUTHOR_NAME"] = "Somebody else"
        self.commit("unexpected author")
        proc = self.call(self.command(), self.root, check=False)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"unexpected author", proc.stderr)
        self.assertEqual(self.store_bytes(), self.initial)


if __name__ == "__main__":
    unittest.main(verbosity=2)
