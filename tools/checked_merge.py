#!/usr/bin/env python3
"""Check the joined Lean tree against a numbered baseline and every parent."""
import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import uuid
import urllib.request


def run(args, **kwargs):
    return subprocess.run([str(a) for a in args], check=True, **kwargs)


def certified_names(verdict):
    """The meaning changes this verdict records a justifying theorem for (POLICY-A point 4).

    A row counts only when it names both the declaration and the theorem: the point of the
    record is that nothing is accepted without saying what justifies it.
    """
    rows = verdict.get("meaning_certified")
    if not isinstance(rows, list):
        return set()
    return {r["name"] for r in rows
            if isinstance(r, dict) and isinstance(r.get("name"), str)
            and isinstance(r.get("theorem"), str) and r["theorem"]}


def meaning_ok(verdict):
    """POLICY-A (Kiran, 2026-12-23): a meaning change is allowed only with a proved equality.

    Empty is clean as it always was. Otherwise EVERY changed declaration must appear in
    `meaning_certified`, which `leanfacts certify` writes only for a declaration whose tree
    keeps the stock definition and proves the new one equal to it using standard axioms alone.
    A single uncertified entry makes the whole verdict red: a partly justified meaning change is
    not a justified one, and `meaning_uncertified` being present at all is enough to refuse.
    """
    meaning = verdict.get("meaning_changed")
    if meaning == []:
        return True
    if not isinstance(meaning, list) or verdict.get("meaning_uncertified"):
        return False
    return set(meaning) <= certified_names(verdict)


def certify_causes(facts, build, verdict, env, root):
    """Fill in POLICY-A certificates for a `tree-check` verdict, in place.

    Kiran 2026-12-28 "certify by cause" and 2026-12-29 "conditional certify" are
    implemented in `mochi-statement-check`, which is what judges a LANDED head.
    The merge path judges a JOINED TREE, and it gets its verdict by running
    `leanfacts tree-join` here. The comparison never emits
    `meaning_certified`, because certification is a separate step that asks the
    real environment. So `meaning_ok` saw a non-empty `meaning_changed` with no
    certificates and refused every certified refinement, which is how a join of
    a head carrying 725 certified meaning changes was refused while all five of
    its `_stock` equalities verified.

    Same rule as the landed path: certify the DEFINITIONS in each flagged
    theorem's `meaning_causes` once each, and a theorem counts only when every
    one of its causes does. A theorem with no recorded cause is never certified.

    (The landed path keeps its own copy of this roll-up because
    `mochi-statement-check` runs from a heredoc on the box with no importable
    siblings. The two must stay in step; de-duplicating them needs the box's
    install layout to change, which is not this change.)
    """
    meaning = verdict.get("meaning_changed") or []
    if not meaning:
        return verdict
    causes = verdict.get("meaning_causes")
    causes = causes if isinstance(causes, dict) else {}
    wanted = sorted({d for t in meaning for d in causes.get(t) or ()})
    if not wanted:
        verdict["meaning_uncertified"] = [
            dict(name=t, causes=[], reason="tree-check attributed no changed definition to it")
            for t in meaning]
        return verdict
    # cwd is the TREE, not the repo root: elan picks the toolchain from the working
    # directory, so running this from the root selects the default one and `certify`
    # refuses with "asks for leanprover/lean4:v4.34.1 but is running against ...v4.29.1".
    # Its own docstring warns about this and it cost one join run to rediscover.
    done = subprocess.run([str(facts), "certify", ".", *wanted],
                          cwd=str(build), env=env, capture_output=True, text=True)
    try:
        report = json.loads(done.stdout)
    except ValueError:
        why = "leanfacts certify did not answer (exit %d): %s" % (
            done.returncode, (done.stderr or "").strip()[-200:])
        verdict["meaning_uncertified"] = [dict(name=t, reason=why) for t in meaning]
        return verdict
    rows = {r.get("name"): r for r in report.get("certified") or [] if isinstance(r, dict)}
    bad = {u.get("name"): u.get("reason") for u in report.get("uncertified") or []
           if isinstance(u, dict)}
    certified, uncertified = [], []
    for t in meaning:
        cs = list(causes.get(t) or ())
        missing = [d for d in cs if d not in rows]
        if cs and not missing:
            certified.append(dict(name=t, causes=cs,
                                  theorem=", ".join(rows[d].get("theorem") or "" for d in cs),
                                  via=[rows[d] for d in cs]))
        else:
            uncertified.append(dict(
                name=t, causes=cs,
                reason="no changed definition was attributed to it" if not cs else
                "these changed definitions have no proved equality to stock: "
                + "; ".join("%s (%s)" % (d, bad.get(d, "not certified")) for d in missing)))
    verdict["meaning_certified"] = certified
    if uncertified:
        verdict["meaning_uncertified"] = uncertified
    verdict["meaning_definitions_certified"] = sorted(rows)
    return verdict


def clean(verdict):
    # `meaning_exact` stays required: it says the fingerprint fixpoint converged, and an
    # imprecise `meaning_changed` list is not one worth certifying against.
    return (verdict.get("ok") is True and verdict.get("meaning_exact") is True
            and all(verdict.get(k) == [] for k in
                    ("statements_changed", "spec_defs_changed", "approved_changed"))
            and meaning_ok(verdict))


def orphaned_check(row, superseded=False):
    """Only a current checker may make a progress row hide a completed verdict."""
    if row.get("checking") is not True:
        return False
    # The statement checker holds its single-writer lock across all retries.
    # A later history row means it has finished or abandoned this check.
    if superseded:
        return True
    try:
        result = subprocess.run(
            ["systemctl", "show", "mochi-statements@mochi.service", "--timestamp=unix",
             "--property=ActiveState", "--property=ExecMainStartTimestamp"],
            capture_output=True, text=True, timeout=5)
        if result.returncode:
            return False
        state = dict(line.split("=", 1) for line in result.stdout.splitlines() if "=" in line)
        if state.get("ActiveState") in ("inactive", "failed"):
            return True
        if state.get("ActiveState") not in ("active", "activating", "deactivating", "reloading"):
            return False
        start = state.get("ExecMainStartTimestamp", "")
        if not start.startswith("@") or not start[1:].isdecimal():
            return False
        if not isinstance(row.get("checked"), str):
            return False
        checked = datetime.fromisoformat(row["checked"].replace("Z", "+00:00"))
        # Progress timestamps have second precision; keep a conservative margin.
        return checked.tzinfo is not None and checked.timestamp() + 1 < int(start[1:])
    except (OSError, ValueError, TypeError, KeyError, subprocess.TimeoutExpired):
        return False


def numbered_verdicts(path):
    rows = json.loads(path.read_text())
    if not isinstance(rows, list):
        raise ValueError("box verdict history is not a list")
    latest = {}
    for index, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError("invalid box verdict row")
        if orphaned_check(row, superseded=index < len(rows) - 1):
            continue
        n = row.get("at")
        if row.get("schema") == 2 and type(n) is int and n > 0 and row.get("heads") == [n]:
            latest[n] = row
        elif row.get("schema") != 2 and type(n) is int and n > 0 and row.get("ok") is False:
            # Legacy successes are not certificates. A recorded failure still
            # blocks until an actual schema-2 numbered comparison supersedes it.
            latest[n] = row
    return latest


# Exits that mean the CHECK did not finish, as against a verdict on the statements:
# 5 is the checker's own exception path (a failed `mochi log` or `workspace new` -- a
# deploy restarting mochid under a run is the ordinary cause) and 124 is its wall-clock
# timeout. Both say nothing about the statements, so a consumer must not read them as
# red. A real statement verdict -- 3 from tree-check, or 4 for a comparison that is not
# clean -- is NOT here and still counts as red (C31-R-statements-restart).
UNFINISHED_EXITS = (5, 124)


def unfinished(row):
    """Did this check fail to reach a verdict, rather than return a bad one?"""
    if not isinstance(row, dict):
        return False
    return row.get("checking") is True or row.get("exit") in UNFINISHED_EXITS


def numbered_green(row):
    if not isinstance(row, dict):
        return False
    n = row.get("at")
    context = row.get("context")
    return (row.get("schema") == 2 and type(n) is int and n > 0 and row.get("heads") == [n]
            and row.get("ok") is True and type(row.get("exit")) is int and row.get("exit") == 0
            and row.get("checked_at") == row.get("at")
            and not any(row.get(k) for k in ("checking", "stale", "rebaselined"))
            and isinstance(context, str) and len(context) == 64
            and all(c in "0123456789abcdef" for c in context)
            and (clean(row) or row.get("baseline") is True))


def box_green(heads, baseline, verdicts, history, remembered=None):
    """An additional restriction; it never substitutes for the joined check."""
    known = numbered_verdicts(history)
    saved = numbered_verdicts(remembered) if remembered else {}
    if not numbered_green(known.get(baseline, saved.get(baseline, {}))):
        raise RuntimeError("the numbered box baseline is no longer green; no publisher sent")
    checked = numbered_verdicts(verdicts)
    for n in heads:
        row = checked.get(n, {})
        if (not numbered_green(row) or not clean(row) or row.get("from") != baseline
                or (n in known and not numbered_green(known[n]))):
            raise RuntimeError(f"head {n} lacks a completed green box verdict; no publisher sent")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old_spec", type=Path)
    parser.add_argument("workspace")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--remote")
    target.add_argument("--local", action="store_true")
    parser.add_argument("--mochi", type=Path)
    parser.add_argument("--leanfacts", type=Path)
    parser.add_argument("--baseline-change", type=int)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--command", choices=("refresh", "new", "claim", "release", "merge-heads"), default="refresh")
    parser.add_argument("--obligation")
    parser.add_argument("--expected-heads", help="restrict publication to this exact comma-separated frontier")
    parser.add_argument("--box-verdicts", type=Path, help="add mandatory independent numbered-head verdict checks")
    parser.add_argument("--box-history", type=Path)
    parser.add_argument("--box-baseline", type=Path, help="previously observed numbered box green retained across history truncation")
    parser.add_argument("--regress", action="store_true", help="also run the full regression gate on the joined tree")
    opts = parser.parse_args()
    root = Path.cwd()
    tools = Path(__file__).resolve().parent
    old = opts.old_spec.resolve(strict=True)
    mochi = (opts.mochi or tools.parent / "spec/.lake/build/bin/mochi").resolve(strict=True)
    facts = (opts.leanfacts or tools.parent / "spec/.lake/build/bin/leanfacts").resolve(strict=True)
    report = opts.out.resolve()
    report.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1", LEAN_NUM_THREADS="6")
    for key in ("MOCHI_CHECKED_HEAD", "MOCHI_JOINED_RECEIPT"):
        env.pop(key, None)
    client = subprocess.run([str(mochi), "version", "--checked-merge"], env=env, capture_output=True, text=True)
    if client.returncode or client.stdout != "mochi checked merge client 2\n":
        raise RuntimeError("client does not support mandatory checked merges; nothing sent")
    remote = []
    if opts.remote:
        url = opts.remote.rstrip("/")
        with urllib.request.urlopen(url + "/api/checked-merge", timeout=30) as response:
            if response.read() != b"mochi checked merge 2\n":
                raise RuntimeError("server does not support mandatory checked merges; nothing sent")
        remote = ["--remote", url]
    baseline = opts.baseline_change
    if baseline is None:
        baseline = int((old.parent / ".mochi/base").read_text().strip())
    if baseline <= 0:
        raise RuntimeError("a checked numbered baseline is required")
    expected = None
    if opts.expected_heads is not None:
        parts = opts.expected_heads.split(",")
        if not parts or any(not p.isdecimal() or int(p) <= 0 for p in parts):
            raise ValueError("expected heads must be positive numbered changes")
        expected = [int(p) for p in parts]
        if expected != sorted(set(expected)):
            raise ValueError("expected heads must be sorted and unique")
    if (opts.box_verdicts is None) != (opts.box_history is None):
        raise ValueError("box verdicts and history must be supplied together")
    if opts.box_baseline and not opts.box_verdicts:
        raise ValueError("a retained box baseline requires the box verdict checks")
    if opts.box_verdicts and (expected is None or not opts.regress):
        raise ValueError("box admission also requires an exact frontier and the regression gate")
    if opts.command in ("claim", "release") and not opts.obligation:
        raise RuntimeError("claim/release needs --obligation")
    if opts.command == "merge-heads" and opts.remote:
        raise RuntimeError("low-level merge-heads is local; use --command new remotely")
    scratch = root / ".worker"
    scratch.mkdir(exist_ok=True)
    local_workspaces = []
    try:
        with tempfile.TemporaryDirectory(prefix="checked-merge-", dir=scratch) as temp:
            temp = Path(temp)
            where = temp if opts.remote else root

            def checkout(base, view=False):
                name = "checked-merge-" + uuid.uuid4().hex[:16]
                run([mochi, "workspace", "new", name, "--base", base,
                     *(["--view"] if view else []), *remote], cwd=where, env=env)
                if opts.local:
                    local_workspaces.append(name)
                return where / "ws" / name

            view = checkout("head", view=True)
            marker = (view / ".mochi/base").read_text().split()
            if not marker or marker[0] != "view" or any(not p.isdecimal() for p in marker[1:]):
                raise RuntimeError("checkout did not return a read-only head view")
            heads = [int(p) for p in marker[1:]]
            if expected is not None and heads != expected:
                raise RuntimeError("main moved before the joined checkout; no publisher sent")
            if opts.box_verdicts:
                box_green(heads, baseline, opts.box_verdicts, opts.box_history, opts.box_baseline)
            spec = view / "spec"
            if not spec.is_dir():
                raise RuntimeError("joined tree has no spec/; refusing unchecked merge")
            # Request-local reuse needs exact bytes and the complete path set.
            # It never promotes a failed tree or takes a hash as an equality.
            node_cache = []

            def nodes(source):
                sources = tuple((str(p.relative_to(source)), p.read_bytes()) for p in sorted(source.rglob("*.lean"))
                                if ".lake" not in p.parts)
                extras = tuple((p, (source / p).read_bytes() if (source / p).exists() else None)
                               for p in ("lean-toolchain", "lake-manifest.json", "pinned"))
                signature = (sources, extras)
                for previous, output in node_cache:
                    if previous == signature:
                        return output
                if not (source / ".lake").exists() and (old / ".lake").is_dir():
                    run(["cp", "-a", "--reflink=auto", old / ".lake", source / ".lake"])
                modules = ["Mochi"] + sorted(".".join(p.relative_to(source).with_suffix("").parts)
                                             for p in (source / "Mochi").rglob("*.lean"))
                run(["nice", "lake", "build", *modules], cwd=source, env=env, stdout=sys.stderr)
                output = temp / (str(len(node_cache)) + ".nodes")
                run([facts, "tree-nodes", source, "Mochi", output], cwd=root, env=env, stdout=sys.stderr)
                node_cache.append((signature, output))
                return output

            joined = nodes(spec)
            # Only numbered checkouts may donate an approval. Even if the
            # baseline is a head, verify the supplied bytes before sharing it.
            inputs = [(baseline, nodes(old))]
            donors = []
            for head in heads:
                parent = checkout(str(head)) / "spec"
                built = nodes(parent)
                donors.extend([str(head), str(built), str(parent / "pinned")])
                if head != baseline:
                    inputs.append((head, built))
                elif built != inputs[0][1]:
                    raise RuntimeError("baseline differs from numbered parent; no publisher sent")
            checks = []
            for number, previous in inputs:
                checked = subprocess.run([str(facts), "tree-join", str(previous), str(joined),
                                          str(spec / "pinned"), str(number), *donors],
                                         cwd=root, env=env, capture_output=True, text=True)
                report.write_text(checked.stdout)
                if checked.returncode:
                    print(checked.stdout + checked.stderr, file=sys.stderr)
                    raise RuntimeError(f"joined-tree statement check failed ({checked.returncode}) from {number}; no publisher sent")
                verdict = json.loads(checked.stdout)
                # POLICY-A reaches the merge path too: a meaning change justified by a
                # proved equality to stock counts as clean here exactly as it does for a
                # landed head. The joined tree is already built above, so `certify` can
                # ask the real environment about it.
                certify_causes(facts, spec, verdict, env, root)
                report.write_text(json.dumps(verdict, indent=1) + "\n")
                if not clean(verdict):
                    raise RuntimeError(f"joined-tree check from {number} is not an exact empty residual delta; no publisher sent")
                checks.append(dict(at=number, verdict=verdict))
            report.write_text(json.dumps(checks[0]["verdict"], indent=1) + "\n")
            receipt = dict(mochi_joined_check=2, baseline=baseline, heads=heads, checks=checks)
            receipt_file = report.with_suffix(report.suffix + ".receipt.json")
            receipt_file.write_text(json.dumps(receipt, separators=(",", ":")))
            report.with_suffix(report.suffix + ".heads.json").write_text(json.dumps(heads) + "\n")
            if opts.regress:
                gate = view / "tools/fuzz/regress/run_all.sh"
                if not gate.is_file():
                    raise RuntimeError("joined tree has no regression gate; no publisher sent")
                # PER-GATE CHECKPOINT, keyed by the joined tree's CONTENT HASH.
                #
                # This runs the whole suite on the joined tree, and on 2026-12-24 systemd
                # killed it at the 30 min TimeoutStartSec partway through: 31 minutes of
                # CPU and every finished gate discarded, and the retry began again from
                # nothing with the same timeout ahead of it. run_all.sh records each
                # finished gate against the hash of the tree it tested, so a retry on the
                # same joined tree skips what is done and only the gate that was in flight
                # is lost. The hash is of the CONTENT: a join that resolves differently,
                # or any regenerated file, is a different tree and the checkpoint is
                # ignored rather than certifying something that was never tested.
                #
                # The file lives beside the other artefacts of this attempt, so it
                # survives a kill and is thrown away with the attempt.
                ckpt = report.with_suffix(report.suffix + ".regress-checkpoint")
                run(["sh", gate], cwd=view,
                    env=dict(env, MOCHI_REGRESS_CHECKPOINT=str(ckpt)), stdout=sys.stderr)
            if opts.box_verdicts:
                # A red verdict published during the build/test window wins.
                box_green(heads, baseline, opts.box_verdicts, opts.box_history, opts.box_baseline)
            print(f"joined-tree statements clean against baseline and every head {heads}; publishing with receipt", flush=True)
            command = {"refresh": ["refresh", opts.workspace],
                       "new": ["workspace", "new", opts.workspace, "--base", "head"],
                       "claim": ["claim", opts.obligation or "", "--workspace", opts.workspace],
                       "release": ["release", opts.obligation or "", "--workspace", opts.workspace],
                       "merge-heads": ["merge-heads"]}[opts.command]
            return subprocess.run([str(mochi), *command, *remote], cwd=root,
                                  env=dict(env, MOCHI_CHECKED_HEAD=",".join(map(str, heads)),
                                           MOCHI_JOINED_RECEIPT=str(receipt_file))).returncode
    finally:
        for name in local_workspaces:
            subprocess.run([str(mochi), "workspace", "rm", name, "--discard-unlanded"], cwd=root, env=env,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"checked merge: {error}", file=sys.stderr)
        sys.exit(4)
