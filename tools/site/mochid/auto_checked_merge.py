#!/usr/bin/env python3
"""Box worker: certify numbered parents, then publish a gated, frontier-bound join."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import uuid

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from checked_merge import clean, numbered_green, numbered_verdicts


def atomic(path, value, mode=None):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    with temp.open("w") as out:
        json.dump(value, out, indent=1)
        out.write("\n")
        out.flush()
        if mode is not None:
            os.fchmod(out.fileno(), mode)
        os.fsync(out.fileno())
    os.replace(temp, path)


def frontier(changes):
    graph, main = {}, set()
    for row in changes:
        n, deps = row.get("id"), row.get("deps")
        if (type(n) is not int or n <= 0 or n in graph or not isinstance(deps, list)
                or any(type(d) is not int or d <= 0 or d >= n for d in deps)
                or type(row.get("landed")) is not bool):
            raise ValueError("invalid landed change graph")
        graph[n] = deps
        if row["landed"]:
            main.add(n)

    def ancestors(n):
        seen, todo = set(), [n]
        while todo:
            i = todo.pop()
            if i not in graph:
                raise ValueError("log is missing a dependency")
            if i not in seen:
                seen.add(i)
                todo.extend(graph[i])
        return seen

    covered, todo = set(), [d for n in main for d in graph[n]]
    while todo:
        n = todo.pop()
        if n not in graph:
            raise ValueError("log is missing a dependency")
        if n not in covered:
            covered.add(n)
            todo.extend(graph[n])
    return sorted(main - covered), main, ancestors


def select_baseline(heads, main, ancestors, rows):
    common = set.intersection(*(ancestors(n) for n in heads))
    eligible = [n for n, row in rows.items()
                if n in common and n in main and numbered_green(row)]
    return max(eligible, default=None)


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


class Worker:
    def __init__(self, args):
        self.args = args
        self.work = args.work.resolve()
        self.work.mkdir(parents=True, exist_ok=True)
        self.env = dict(os.environ, MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1",
                        MOCHI_TYPED_RESOLVE="0", MOCHI_RESOLVE_RETRY="0", LEAN_NUM_THREADS="6")
        for key in ("MOCHI_REMOTE", "MOCHI_JOINED_RECEIPT", "MOCHI_CHECKED_HEAD"):
            self.env.pop(key, None)
        self.remote = ["--remote", args.remote.rstrip("/")]
        self.cache = []

    def cli(self, command, cwd):
        result = subprocess.run([str(self.args.mochi), *command, *self.remote, "--json"],
                                cwd=cwd, env=self.env, text=True, capture_output=True)
        if result.returncode:
            # Authentication output is deliberately not echoed.
            raise RuntimeError(f"mochi {command[0]} failed ({result.returncode}); no retry")
        return json.loads(result.stdout)

    def heads(self, cwd):
        return frontier(self.cli(["log"], cwd)["changes"])

    def checkout(self, number, cwd):
        name = "auto-check-" + uuid.uuid4().hex
        reply = self.cli(["workspace", "new", name, "--base", str(number)], cwd)
        root = cwd / "ws" / name
        if (reply.get("base") != number or reply.get("conflicted")
                or (root / ".mochi/base").read_text().strip() != str(number)):
            raise RuntimeError("numbered head checkout has the wrong provenance or conflicts")
        # These checkouts can never be landed from.
        (root / ".mochi/base").unlink()
        return root / "spec"

    def nodes(self, spec, temp):
        signature = tuple((str(p.relative_to(spec)), p.read_bytes())
                          for p in sorted(spec.rglob("*"))
                          if p.is_file() and ".lake" not in p.parts)
        for previous, nodes in self.cache:
            if previous == signature:
                return nodes
        seed = self.args.source / "spec/.lake"
        if seed.is_dir():
            subprocess.run(["cp", "-a", "--reflink=auto", str(seed), str(spec / ".lake")], check=True)
        mods = ["Mochi"] + sorted(".".join(p.relative_to(spec).with_suffix("").parts)
                                     for p in (spec / "Mochi").rglob("*.lean"))
        subprocess.run(["nice", "lake", "build", *mods], cwd=spec, env=self.env,
                       stdout=sys.stderr, check=True)
        out = temp / (str(len(self.cache)) + ".nodes")
        subprocess.run([str(self.args.leanfacts), "tree-nodes", str(spec), "Mochi", str(out)],
                       env=self.env, stdout=sys.stderr, check=True)
        self.cache.append((signature, out))
        return out

    def certify(self, number, baseline, base_nodes, cwd, ancestors):
        started = time.monotonic()
        context = hashlib.sha256(json.dumps(sorted(ancestors(number))).encode()).hexdigest()
        row = dict(schema=2, at=number, heads=[number], checked_at=number,
                   context=context, **{"from": baseline},
                   producer="mochi-auto-checked-merge", ok=False, exit=5)
        try:
            spec = self.checkout(number, cwd)
            nodes = self.nodes(spec, cwd)
            result = subprocess.run([str(self.args.leanfacts), "tree-check", str(base_nodes),
                                     str(nodes), str(spec / "pinned")], env=self.env,
                                    capture_output=True, text=True)
            verdict = json.loads(result.stdout)
            row.update(verdict, ok=result.returncode == 0 and clean(verdict),
                       exit=result.returncode if result.returncode else (0 if clean(verdict) else 4))
        except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
            # No command arguments, authentication output or unbounded diagnostics.
            row.update(error=type(error).__name__)
        row.update(secs=round(time.monotonic() - started, 3),
                   checked=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
        file = self.args.head_verdicts
        rows = json.loads(file.read_text()) if file.exists() else []
        if not isinstance(rows, list):
            raise ValueError("numbered-head verdict history is not a list")
        atomic(file, (rows + [row])[-300:], mode=0o644)
        print(f"auto-checked-merge: head {number} from {baseline} "
              f"{'green' if row['ok'] else 'RED'} ({row['secs']}s)", flush=True)
        return row["ok"]

    def establish_baseline(self, heads, main, ancestors, known, temp):
        """A missing numbered verdict is checked, never inferred from a view ID."""
        ref_file = self.args.green_receipt
        if ref_file is None or not ref_file.exists():
            return None
        ref = json.loads(ref_file.read_text())
        name = ref.get("nodes")
        heads_ref = ref.get("heads")
        context = ref.get("context")
        if (ref.get("schema") != 2 or not isinstance(name, str) or Path(name).name != name
                or type(ref.get("at")) is not int or ref["at"] <= 0
                or not isinstance(heads_ref, list) or not heads_ref
                or any(type(n) is not int or n <= 0 for n in heads_ref)
                or heads_ref != sorted(set(heads_ref)) or max(heads_ref) != ref["at"]
                or not isinstance(context, str) or len(context) != 64
                or any(c not in "0123456789abcdef" for c in context)):
            raise ValueError("invalid durable box-green receipt; refusing to rebaseline")
        nodes = ref_file.parent / name
        if (digest(nodes) != ref.get("nodes_sha256")
                or digest(Path(str(nodes) + ".decls")) != ref.get("decls_sha256")):
            raise ValueError("durable box-green nodes/receipt do not agree; refusing to rebaseline")
        common = set.intersection(*(ancestors(n) for n in heads)) & main
        if not common:
            return None
        number = max(common)
        if number in known and not numbered_green(known[number]):
            return None
        spec = self.checkout(number, temp)
        out = self.nodes(spec, temp)
        result = subprocess.run([str(self.args.leanfacts), "tree-check", str(nodes), str(out),
                                 str(spec / "pinned")], env=self.env, capture_output=True, text=True)
        verdict = json.loads(result.stdout)
        if result.returncode or not clean(verdict):
            print("auto-checked-merge: common ancestor does not preserve the durable box green; nothing sent", flush=True)
            return None
        # This is an actual new numbered comparison against the verified saved
        # whole-main nodes. It neither changes those nodes nor advances the main
        # checker's baseline. Missing declarations or meaning changes refuse.
        row = dict(verdict, schema=2, at=number, heads=[number], checked_at=number, exit=0,
                   context=hashlib.sha256(json.dumps(sorted(ancestors(number))).encode()).hexdigest(),
                   **{"from": ref["at"]}, from_heads=ref["heads"],
                   reference_nodes_sha256=ref["nodes_sha256"], producer="mochi-auto-checked-merge")
        print(f"auto-checked-merge: numbered baseline {number} checked against durable box green {ref['heads']}", flush=True)
        return number, row, spec, out

    def run(self):
        lock = (self.work / "lock").open("a")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("auto-checked-merge: another worker is running; nothing sent", flush=True)
            return 0
        for previous in self.work.glob("attempt-*"):
            marker = previous / ".auto-checked-merge-owned"
            if (previous.is_dir() and not previous.is_symlink() and marker.is_file()
                    and marker.read_text() == self.args.remote.rstrip("/") + "\n"):
                shutil.rmtree(previous)
        with tempfile.TemporaryDirectory(prefix="attempt-", dir=self.work) as scratch:
            temp = Path(scratch)
            (temp / ".auto-checked-merge-owned").write_text(self.args.remote.rstrip("/") + "\n")
            heads, main, ancestors = self.heads(temp)
            if len(heads) < 2:
                print(f"auto-checked-merge: frontier {heads}; no join needed", flush=True)
                return 0
            known = numbered_verdicts(self.args.statements)
            if any(n in known and not numbered_green(known[n]) for n in heads):
                print(f"auto-checked-merge: frontier {heads} has a red or unfinished head; nothing sent", flush=True)
                return 0
            # Retain only an actually observed green box record. Public history
            # is bounded to 300 rows; truncation must not erase our trust anchor.
            # A later red record in the live history always supersedes this copy.
            saved_file = self.work / "numbered-baseline.json"
            saved = {}
            if saved_file.exists():
                receipt = json.loads(saved_file.read_text())
                row = receipt["verdict"]
                digest = hashlib.sha256(json.dumps(row, sort_keys=True).encode()).hexdigest()
                if (receipt.get("remote") != self.args.remote.rstrip("/") or receipt.get("sha256") != digest
                        or not numbered_green(row) or row.get("heads") != [row.get("at")]):
                    raise ValueError("retained numbered box baseline is corrupt or belongs to another project")
                saved[row["at"]] = row
            eligible = dict(saved)
            eligible.update(known)
            base = select_baseline(heads, main, ancestors, eligible)
            prepared = None
            if base is None:
                established = self.establish_baseline(heads, main, ancestors, known, temp)
                if established is None:
                    print(f"auto-checked-merge: frontier {heads} has no trusted green numbered common ancestor; nothing sent", flush=True)
                    return 0
                base, row, spec, out = established
                prepared = spec, out
                eligible[base] = row
            anchor = eligible[base]
            atomic(saved_file, dict(remote=self.args.remote.rstrip("/"), verdict=anchor,
                                    sha256=hashlib.sha256(json.dumps(anchor, sort_keys=True).encode()).hexdigest()))
            baseline_history = temp / "numbered-baseline.json"
            atomic(baseline_history, [anchor])
            if prepared:
                old_spec, base_nodes = prepared
            else:
                old_spec = self.checkout(base, temp)
                base_nodes = self.nodes(old_spec, temp)
            green = [self.certify(n, base, base_nodes, temp, ancestors) for n in heads]
            if not all(green):
                print("auto-checked-merge: at least one numbered head is RED; no publisher sent", flush=True)
                return 0
            if self.heads(temp)[0] != heads:
                print("auto-checked-merge: main moved during head checks; no publisher sent", flush=True)
                return 0
            # The official driver independently builds the joined tree, checks
            # baseline AND every actual parent, runs the joined regression suite,
            # re-reads both histories, and submits the exact frontier receipt.
            # A landing after this point is refused by the server at commit.
            name = "auto-join-" + uuid.uuid4().hex
            command = [sys.executable, str(self.args.checker), str(old_spec), name,
                       *self.remote, "--mochi", str(self.args.mochi),
                       "--leanfacts", str(self.args.leanfacts), "--command", "new",
                       "--baseline-change", str(base), "--expected-heads", ",".join(map(str, heads)),
                       "--box-verdicts", str(self.args.head_verdicts), "--box-history", str(self.args.statements),
                       "--box-baseline", str(baseline_history),
                       "--regress", "--out", str(self.work / "joined-check.json")]
            print(f"auto-checked-merge: checking join {heads} against box baseline {base}", flush=True)
            result = subprocess.run(command, cwd=temp, env=self.env)
            if result.returncode:
                print(f"auto-checked-merge: join refused/failed ({result.returncode}); no automatic retry", flush=True)
                return result.returncode
            after = self.heads(temp)[0]
            print(f"auto-checked-merge: checked join published; frontier now {after}", flush=True)
            return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", required=True)
    parser.add_argument("--mochi", type=Path, required=True)
    parser.add_argument("--leanfacts", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True, help="installed source, used only for its build cache")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--statements", type=Path, required=True)
    parser.add_argument("--head-verdicts", type=Path, required=True)
    parser.add_argument("--green-receipt", type=Path,
                        help="existing statement checker's hashed last-green nodes; never modified")
    args = parser.parse_args()
    for key in ("mochi", "leanfacts", "checker", "source", "statements"):
        setattr(args, key, getattr(args, key).resolve(strict=True))
    args.head_verdicts = args.head_verdicts.resolve()
    if args.green_receipt:
        args.green_receipt = args.green_receipt.resolve()
    return Worker(args).run()


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print("auto-checked-merge: refused: " + str(error), file=sys.stderr)
        sys.exit(4)
