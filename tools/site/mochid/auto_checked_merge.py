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
from checked_merge import clean, numbered_green, numbered_verdicts, unfinished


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

# How long to wait after an attempt that published nothing, by how many times in a row
# that has now happened for the SAME heads. The timer fires a minute after each run ends,
# so without this the box repeats an 8-9 minute check of the same heads for the same
# verdicts for ever -- which is what it was doing on 2026-12-21, holding the
# checked-merge lock against manual joins the whole time (Kiran's item).
BACKOFF_MINUTES = [15, 30, 60, 120, 240, 360]


def settled_heads(file):
    """(head, context, baseline) -> the verdict already published for that exact triple.

    THE LIVELOCK (lead, 2026-12-24). Certifying one head takes about 7 minutes -- 2080
    438 s, 2085 438 s, 2086 442 s -- and a run that finishes its heads only to find
    `self.heads(temp)[0] != heads` ends with "main moved during head checks; no publisher
    sent" and throws ALL of it away. With landings every 10-20 minutes a frontier of three
    or more heads may never finish, and while it does not, agents land onto the fork --
    which is how 2072's conflicts happened. Main sat forked on [2085, 2086, 2087+] for
    about an hour.

    A head's verdict does not depend on what else landed: `at` fixes its content,
    `context` fixes its dependency closure and `from` fixes what it was compared against.
    So a completed verdict for that triple is still the verdict after main moves, and the
    next round need only check the heads it has not seen.

    NARROWED TO SUCCESSES, following the statement checker's `settled_contexts`, for its
    reason: a red verdict can legitimately change when the CHECKER moves, and the checker
    is not part of `context`. Re-checking a red head is also where fresh information is
    actually wanted; the cost this removes was re-deriving greens.
    """
    rows = json.loads(file.read_text()) if file.exists() else []
    if not isinstance(rows, list):
        raise ValueError("numbered-head verdict history is not a list")
    out = {}
    for row in rows:
        if not isinstance(row, dict) or row.get("schema") != 2:
            continue
        at, context = row.get("at"), row.get("context")
        if (type(at) is int and at > 0 and row.get("heads") == [at]
                and row.get("checked_at") == at and isinstance(context, str)
                and len(context) == 64):
            key = (at, context, row.get("from"))
            if row.get("ok") is True and row.get("exit") == 0:
                out[key] = True
            else:
                out.pop(key, None)
    return out


class Unavailable(RuntimeError):
    """The check could not be CARRIED OUT, as against a head being red.

    On 2026-12-24 the daemon refused two numbered checkouts while it was busy -- 2080
    after 141.9 s and 2081 after 0.046 s -- and `certify` recorded both heads as RED with
    exit 5, because its row is built red-by-default and the exception branch only added
    the exception's class name. Both heads were in fact fine: re-run by hand on the box
    they checked out clean, conflicted=[], 2080 in about 4.5 minutes. The frontier then
    sat on "same heads and verdicts ... red:2080,2081" and would have gone on calling
    green heads red until something cleared it.

    A refusal is not a verdict. Anything raised as this publishes NO row, so the head
    stays unknown and the next firing tries again. `code` is the CLI's outcome code,
    carried so the log can name it -- authentication output is still never echoed.
    """

    def __init__(self, what, code=None):
        super().__init__(what if code is None else f"{what} (outcome {code})")
        self.code = code


def attempt_key(heads, verdicts, base):
    """What an attempt's outcome depends on: the frontier, the verdicts it reads for
    those heads, and the baseline it would use. If none of that has moved, neither will
    the result, so there is nothing to learn from running again."""
    material = {
        "heads": sorted(heads),
        "base": base,
        "verdicts": {str(n): hashlib.sha256(
            json.dumps(verdicts.get(n), sort_keys=True).encode()).hexdigest()
            for n in sorted(heads)},
    }
    return hashlib.sha256(json.dumps(material, sort_keys=True).encode()).hexdigest()


def backoff_due(state, key, now):
    """None if this attempt should run, else the message saying why it is being skipped.

    A different key always runs: new heads or new verdicts are new information. The same
    key waits out a window that grows with the number of fruitless attempts, so a frontier
    that cannot be joined costs the box one check and then almost nothing."""
    if not state or state.get("key") != key:
        return None
    due = state.get("next_attempt")
    if type(due) is not int or now >= due:
        return None
    mins = max(0, (due - now + 59) // 60)
    return (f"the same heads and verdicts were checked {state.get('attempts', 1)} time(s) "
            f"and published nothing (last: {state.get('result', 'unknown')}); "
            f"waiting another {mins} min before trying again")


def next_state(state, key, result, now):
    """The attempt record. `published` clears it: the frontier has moved and whatever
    comes next is new work."""
    if result == "published":
        return dict(key=key, result=result, at=now, attempts=0, next_attempt=now)
    attempts = (state.get("attempts", 0) + 1) if state and state.get("key") == key else 1
    wait = BACKOFF_MINUTES[min(attempts, len(BACKOFF_MINUTES)) - 1] * 60
    return dict(key=key, result=result, at=now, attempts=attempts, next_attempt=now + wait)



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
        # The record of the last attempt: what was tried, what came of it, and when the
        # same thing may be tried again (Kiran's item, 2026-12-21). Per remote, so a
        # worker pointed at another project cannot read this one's record.
        self.state_file = self.work / "last-attempt.json"
        self.state = None
        if self.state_file.exists():
            try:
                saved = json.loads(self.state_file.read_text())
                if saved.get("remote") == args.remote.rstrip("/"):
                    self.state = saved
            except (ValueError, OSError):
                # An unreadable record costs one extra attempt, never a wrong skip.
                self.state = None

    def record(self, key, result):
        """Write the attempt record. Best effort: failing to write it must not fail the
        run, and the cost of losing it is one repeated attempt, not a wrong decision."""
        try:
            atomic(self.state_file,
                   dict(next_state(self.state, key, result, int(time.time())),
                        remote=self.args.remote.rstrip("/")))
        except OSError as e:
            print(f"auto-checked-merge: could not write the attempt record ({e})", flush=True)

    def cli(self, command, cwd):
        result = subprocess.run([str(self.args.mochi), *command, *self.remote, "--json"],
                                cwd=cwd, env=self.env, text=True, capture_output=True)
        if result.returncode:
            # Authentication output is deliberately not echoed. The OUTCOME CODE is, so
            # the next refusal is legible: a busy daemon refusing on time or admission
            # looked identical to a red head before this.
            raise Unavailable(f"mochi {command[0]} was refused", result.returncode)
        return json.loads(result.stdout)

    def heads(self, cwd):
        return frontier(self.cli(["log"], cwd)["changes"])

    def checkout(self, number, cwd):
        name = "auto-check-" + uuid.uuid4().hex
        reply = self.cli(["workspace", "new", name, "--base", str(number)], cwd)
        root = cwd / "ws" / name
        if (reply.get("base") != number or reply.get("conflicted")
                or (root / ".mochi/base").read_text().strip() != str(number)):
            # Also NOT a verdict on the statements: a checkout that came back wrong is a
            # reason to look again, not a reason to call the head red.
            raise Unavailable("numbered head checkout has the wrong provenance or conflicts")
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
        # Already established for this exact (head, context, baseline): main moving does
        # not unmake it, and re-deriving it is the ~7 minutes a head that made a forked
        # frontier never finish (see `settled_heads`).
        if settled_heads(self.args.head_verdicts).get((number, context, baseline)):
            print(f"auto-checked-merge: head {number} from {baseline} is already green in a "
                  f"published verdict for this exact revision; not checking it again",
                  flush=True)
            return True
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
        except Unavailable as error:
            # The check could not be carried out. Publishing the red-by-default row here
            # is what called two healthy heads RED on 2026-12-24 and stalled the frontier.
            print(f"auto-checked-merge: head {number} from {baseline} could not be checked "
                  f"({error}); recording nothing, so it stays unknown and is retried",
                  flush=True)
            raise
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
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
            # Nothing to learn from repeating an attempt whose inputs have not moved.
            # BEFORE the red-head bail, not after: that bail RETURNS, so with the order
            # reversed it wrote the record every minute and never read it, and a frontier
            # with a red head went on logging "has a red or unfinished head" once a minute
            # -- the very loop this is here to stop (observed on heads [2024, 2025] once
            # 2022 was deployed). Both use the same key, so run 1 records and run 2 skips.
            skip = backoff_due(self.state, attempt_key(heads, known, None), int(time.time()))
            if skip:
                print(f"auto-checked-merge: frontier {heads}: {skip}", flush=True)
                return 0
            # C31-R-statements-restart: a head whose check was KILLED is not a red head.
            # The 2028 deploy killed a run and the checker recorded "2028 FAILED exit 5:
            # mochi workspace failed"; every head that was not green counted as red, so
            # the join backed off for 14 minutes although all heads were green. An
            # infrastructure failure says nothing about the statements, so it is
            # UNFINISHED: no back-off is recorded and the next timer tick tries again.
            # The back-off stays FIRST (2028): an unfinished head records nothing, so no
            # key ever accumulates for it and the skip above cannot suppress its retry.
            stalled = [n for n in heads if n in known and unfinished(known[n])]
            red = [n for n in heads if n in known
                   and not numbered_green(known[n]) and not unfinished(known[n])]
            if red:
                print(f"auto-checked-merge: frontier {heads} has a red head {red}; nothing sent",
                      flush=True)
                self.record(attempt_key(heads, known, None), "red-head")
                return 0
            if stalled:
                # Deliberately no `record`: backing off here is what held the join for
                # 14 minutes, and the condition clears as soon as the checker reruns.
                print(f"auto-checked-merge: frontier {heads} has an unfinished head {stalled} "
                      f"(the check did not complete, not a statement verdict); "
                      f"retrying on the next tick, not backing off", flush=True)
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
            last_common = max(set.intersection(*(ancestors(n) for n in heads)) & main,
                              default=None)
            prepared = None
            # PREFER THE LAST COMMON CHANGE. `select_baseline` takes the newest common
            # ancestor that already has a green numbered verdict; `establish_baseline`
            # checks the last common change against the durable green receipt and was
            # only ever reached when selection found nothing at all. On the box on
            # 2026-12-21 that meant the frontier [2012, 2016, 2017], whose last common
            # change is 2011, was checked against 2005: seven changes of distance for
            # every head, every run, because 2011 had no verdict and 2005 did. Establish
            # 2011 once instead, and fall back to the older green only if that fails.
            if base != last_common:
                established = self.establish_baseline(heads, main, ancestors, known, temp)
                if established is not None:
                    base, row, spec, out = established
                    prepared = spec, out
                    eligible[base] = row
                elif base is not None:
                    print(f"auto-checked-merge: could not establish a baseline at the last "
                          f"common change {last_common}; falling back to the green ancestor "
                          f"{base} ({last_common - base if last_common else '?'} changes further back)",
                          flush=True)
            if base is None:
                print(f"auto-checked-merge: frontier {heads} has no trusted green numbered common ancestor; nothing sent", flush=True)
                self.record(attempt_key(heads, known, None), "no-baseline")
                return 0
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
            key = attempt_key(heads, known, base)
            skip = backoff_due(self.state, key, int(time.time()))
            if skip:
                print(f"auto-checked-merge: frontier {heads} against {base}: {skip}", flush=True)
                return 0
            try:
                green = [self.certify(n, base, base_nodes, temp, ancestors) for n in heads]
            except Unavailable as error:
                # Not recorded as a fruitless attempt: nothing was learned, so the next
                # firing must go at once rather than wait out a backoff on a frontier
                # whose heads are still unknown.
                print(f"auto-checked-merge: frontier {heads} could not be checked "
                      f"({error}); nothing recorded, the next firing retries", flush=True)
                return 0
            if not all(green):
                reds = [n for n, ok in zip(heads, green) if not ok]
                print(f"auto-checked-merge: numbered head(s) {reds} RED against {base}; no publisher sent", flush=True)
                self.record(key, f"red:{','.join(map(str, reds))}")
                return 0
            if self.heads(temp)[0] != heads:
                # Main moving is new information, so this is NOT recorded as a fruitless
                # attempt: the next run has a different frontier and should go at once.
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
                self.record(key, f"join-refused:{result.returncode}")
                return result.returncode
            after = self.heads(temp)[0]
            print(f"auto-checked-merge: checked join published; frontier now {after}", flush=True)
            self.record(key, "published")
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
