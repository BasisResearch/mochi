#!/usr/bin/env python3
"""The green head is published, and a head that cannot be confirmed is not a red head.

Three things, on the real box checker with the same IO fixtures
`statement_baseline_test.py` uses:

  1. K-green-head: when green advances, the revision is PUBLISHED to
     www/statements/green.json so a client can base a workspace on it without
     reading the box -- carrying the revision and what justifies it, and not the
     node file names, which are the state directory's business.

  2. `main_head()` is called a third time only to confirm main has not moved. On a
     loaded box that `mochi log` fails, and raising turned a GREEN head into a
     failed service run: the published history showed `at=1954 ok=True exit=0`
     followed by `at=1954 ok=False exit=5 'mochi log failed (exit 1)'`, and the
     journal showed a green line and then a bare exit 1. An unconfirmed head is not
     red -- it is not KNOWN to be whole, which is what `numbered_only` already
     means -- so the verdict stays ok, green does not advance, and the run says so.

  3. A head that throws was published but never printed, so an operator saw exit 1
     with no reason. It must name the head and the error.
"""
import hashlib
import json
import os
from pathlib import Path
import time
import shutil
import subprocess
import sys
import tempfile


def executable(path, text):
    path.write_text(text)
    path.chmod(0o755)


def fixture(root):
    """The box checker's world: fake mochi, leanfacts and toolchain."""
    bindir = root / "bin"; bindir.mkdir()
    store = root / "store/.mochi"; store.mkdir(parents=True)
    (store / "log").write_text("stable log\n")
    state = root / "state"; state.mkdir()
    (state / "last.nodes").write_text("1781")
    (state / "last.nodes.decls").write_text("decls1781")
    (state / "green.json").write_text(json.dumps(dict(
        schema=2, at=1781, heads=[1781], context=None, nodes="last.nodes",
        nodes_sha256=hashlib.sha256(b"1781").hexdigest(),
        decls_sha256=hashlib.sha256(b"decls1781").hexdigest())))
    (bindir / "mochi-project-env").write_text(
        "\nproject() {{ NAME=mochi; PORT=7890; STORE='{s}'; BIN='{b}'; }}\nis_private() {{ return 1; }}\n".format(
            s=store.parent, b=bindir))
    # `log` can be made to fail from the Nth call, which is how the unconfirmable
    # case is reached: the confirmation is the last `log` of a run.
    executable(bindir / "mochi", r'''#!/usr/bin/env python3
import json, os, pathlib, sys
at = int(os.environ['CASE_AT'])
if sys.argv[1] == 'log':
    n = pathlib.Path(os.environ['LOGS'])
    k = int(n.read_text()) + 1 if n.exists() else 1
    n.write_text(str(k))
    if k > int(os.environ.get('FAIL_LOG_AFTER', '0') or '0') > 0:
        sys.exit(1)
    # a daemon restarting under the run: the first few calls cannot reach it, then it is
    # back. The wording is the client's own for an unreachable remote, which is what the
    # checker classifies on -- a log that merely EXITS non-zero is a refusal, not a
    # restart, and must stay as prompt as it was.
    if k <= int(os.environ.get('FAIL_LOG_FIRST', '0') or '0'):
        sys.stderr.write('error: the remote refused or could not be reached '
                         '(curl: (7) Failed to connect to 127.0.0.1 port 7890)\n')
        sys.exit(1)
    if os.environ.get('REFUSE_LOG'):
        sys.exit(1)                       # answers with a refusal: no stderr signature
    # A forked main: every id in HEADS is a landed head over the same baseline, so none
    # covers another and `main_head()` returns them all (C31-R-statements-loop).
    heads = os.environ.get('HEADS', '')
    if heads:
        rows = [dict(id=1781, deps=[], landed=True)] + [
            dict(id=int(h), deps=[1781], landed=True) for h in heads.split(',')]
        mv = int(os.environ.get('MOVE_AFTER', '0') or '0')
        if mv and k > mv:
            rows.append(dict(id=max(int(h) for h in heads.split(',')) + 1,
                             deps=[1781], landed=True))
        print(json.dumps({'changes': rows}))
        sys.exit(0)
    rows = [dict(id=1781, deps=[], landed=True)]
    if at != 1781:
        rows.append(dict(id=at, deps=[1781], landed=True))
    # a landing that arrives DURING the run: after MOVE_AFTER log calls the head moves
    mv = int(os.environ.get('MOVE_AFTER', '0') or '0')
    if mv and k > mv:
        rows.append(dict(id=at + 1, deps=[at], landed=True))
    print(json.dumps({'changes': rows}))
elif sys.argv[1:3] == ['workspace', 'new']:
    # A deploy restarting mochid under the CHECKOUT, not just under `log`
    # (C31-R-statements-restart).
    wn = pathlib.Path(os.environ['LOGS'] + '.wsnew')
    kn = int(wn.read_text()) + 1 if wn.exists() else 1
    wn.write_text(str(kn))
    if kn <= int(os.environ.get('FAIL_WSNEW_FIRST', '0') or '0'):
        sys.stderr.write('error: the remote refused or could not be reached '
                         '(curl: (7) Failed to connect to 127.0.0.1 port 7890)\n')
        sys.exit(1)
    n = sys.argv[3]; root = pathlib.Path('ws') / n
    (root / '.mochi').mkdir(parents=True)
    b = sys.argv[sys.argv.index('--base') + 1]
    marker = 'view ' + str(at) if b == 'head' else b
    base = {'view': [at]} if b == 'head' else int(b)
    (root / '.mochi/base').write_text(marker)
    (root / 'spec/Mochi').mkdir(parents=True)
    (root / 'spec/lean-toolchain').write_text('leanprover/lean4:v4.34.1')
    (root / 'spec/Mochi.lean').touch()
    conflicted = ['spec/Mochid.lean'] if os.environ.get('CASE_CONFLICT') else []
    print(json.dumps(dict(base=base, conflicted=conflicted)))
''')
    toolchain = root / "lean/leanprover--lean4---v4.34.1/bin"; toolchain.mkdir(parents=True)
    executable(toolchain / "lake", '#!/bin/sh\nexit "${BUILD_RC:-0}"\n')
    # C31-R-statements-deadline: the deadline path asks systemd for another run.
    executable(bindir / "systemd-run", '#!/bin/sh\necho "$@" >> "$RERUNS"\n')
    executable(bindir / "systemctl", '#!/bin/sh\necho "systemctl $@" >> "$RERUNS"\n')
    executable(bindir / "leanfacts", '''#!/bin/sh
case "$1" in
 tree-nodes) [ -z "$BUILD_SLEEP" ] || sleep "$BUILD_SLEEP"
   echo "$CASE_AT" > "$4"; echo "decls$CASE_AT" > "$4.decls" ;;
 tree-check)
   ok=false; [ "$CASE_RC" != 0 ] || ok=true
   printf '{"ok": %s, "statements_changed": [], "spec_defs_changed": []}\\n' "$ok"
   exit "$CASE_RC" ;;
 *) exit 99 ;;
esac
''')
    # `sleep` is here for BUILD_SLEEP: the fakes run on PATH=<toolchain>/bin:/usr/bin:/bin,
    # and on a non-FHS host neither of the last two holds it, so the delay silently did
    # nothing and the deadline case could not fire.
    for name in ("rsync", "find", "sed", "sort", "date", "cat", "mv", "stat", "rm", "python3",
                 "sleep"):
        target = shutil.which(name)
        if target:
            (toolchain / name).symlink_to(target)
    return bindir, state


def run(script, root, bindir, state, **case):
    # bindir FIRST on PATH: the checker finds mochi and leanfacts by absolute path, but it
    # calls `systemd-run` by name, and without this the fake is skipped and the real one
    # runs (and fails, unprivileged) -- the rerun case would then be testing systemd.
    env = dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ.get("PATH", ""),
               MOCHI_BIN_DIR=str(bindir), MOCHI_STATEMENTS_DIR=str(state),
               MOCHI_WWW=str(root / "www"), MOCHI_BUILD_CACHE=str(root / "cache"),
               MOCHI_LEAN=str(root / "lean"), LOGS=str(root / "logs"),
               RERUNS=str(root / "reruns"),
               # The settle that closes C31-R-statements-trigger-race waits for the
               # daemon's view to catch up with the log, and the log here has ALWAYS just
               # moved, so every run would pay it. Off by default so the cases stay fast;
               # the one case that is about the race turns it on explicitly.
               MOCHI_STATEMENTS_SETTLE_TRIES="0")
    env.update({k: str(v) for k, v in case.items()})
    (root / "logs").unlink(missing_ok=True)
    (root / "logs.wsnew").unlink(missing_ok=True)
    (root / "reruns").unlink(missing_ok=True)
    return subprocess.run(["sh", str(script)], env=env, capture_output=True, text=True)


# Collected, not raised: these cases are INDEPENDENT (each gets a fresh fixture root), and
# aborting at the first one hides every later fault. That is not hypothetical -- on the box
# the across-runs reuse had two faults, the first was case 3 of 5, and "52 passed, 1 failed"
# was read as "the sole-head case passed" when it had never run. Fixing fault 1 made case 5
# fail for the first time, which is how the green-sticks bug surfaced at all.
FAILED = []


def _why(error):
    """One line of a failure, so a run's summary stays readable."""
    text = " ".join(str(error).split())
    return (text[:300] + "...") if len(text) > 300 else text


def case(name, fn):
    script = Path(__file__).resolve().with_name("mochi-statement-check")
    try:
        with tempfile.TemporaryDirectory(prefix="mochi-statement-green-") as tmp:
            root = Path(tmp).resolve()
            bindir, state = fixture(root)
            fn(script, root, bindir, state)
    except Exception as error:
        FAILED.append((name, error))
        print("FAIL:", name, "--", type(error).__name__ + ":", _why(error), flush=True)
        return False
    print("ok:", name)
    return True


def report(label, total=None):
    """The verdict for a whole run, after every case has had its turn."""
    if FAILED:
        print("%s: %d case(s) FAILED: %s"
              % (label, len(FAILED), "; ".join(n for n, _ in FAILED)), flush=True)
        return 1
    print("%s: ok%s" % (label, "" if total is None else " (%d cases)" % total), flush=True)
    return 0


def published_green(script, root, bindir, state):
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0)
    assert r.returncode == 0, (r.returncode, r.stderr[-400:])
    assert json.loads((state / "green.json").read_text())["at"] == 1786, "green did not advance"
    pub = root / "www/statements/green.json"
    assert pub.exists(), "green was not published for clients to read"
    g = json.loads(pub.read_text())
    assert g["at"] == 1786 and g["heads"] == [1786], g
    assert "checked" in g and g.get("schema") == 2, g
    for secret in ("nodes", "nodes_sha256", "decls_sha256"):
        assert secret not in g, "the published pointer carries %s, which is the state dir's" % secret
    # Mochi/Forge/Json.lean's parser, which is what every client reads this with,
    # accepts no whitespace between tokens: a pretty-printed pointer parses nowhere.
    raw = pub.read_text()
    outside = "".join(raw.split('"')[::2])        # everything not inside a string
    assert not any(c in outside for c in " \n\t"), \
        "the published pointer has whitespace between tokens, which no client can parse: %r" % raw[:120]


def unconfirmed_is_not_red(script, root, bindir, state):
    # fail every `log` after the second, so the head is checked and only the
    # confirmation that main is unmoved fails
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0, FAIL_LOG_AFTER=2)
    out = r.stdout + r.stderr
    assert r.returncode == 0, ("an unconfirmable head reddened the run", r.returncode, out[-500:])
    rows = [x for x in json.loads((root / "www/statements/mochi.json").read_text())
            if not x.get("checking")]
    assert rows and rows[-1]["ok"] is True, ("the verdict was not kept green", rows[-1:])
    assert rows[-1].get("numbered_only") is True, ("not marked numbered_only", rows[-1:])
    assert json.loads((state / "green.json").read_text())["at"] == 1781, \
        "green advanced on a head it could not confirm"
    assert "could not confirm main is unmoved" in out, ("the run did not say so", out[-400:])


def failing_head_is_named(script, root, bindir, state):
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0, CASE_CONFLICT=1)
    out = r.stdout + r.stderr
    assert r.returncode == 1, ("a conflicted checkout did not fail the run", r.returncode)
    assert "1786" in out and "conflict" in out.lower(), \
        ("the failing head was not named with its reason", out[-400:])


def reruns_when_the_log_moved(script, root, bindir, state):
    # The .path unit fires on the log and systemd does not queue a second firing while
    # the service is active, so landings arriving mid-run were never checked and the
    # unit went inactive with them unexamined (1976/1977, while the 1975 run worked).
    # A round that ends with the log moved must go round again.
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0, MOVE_AFTER=3)
    out = r.stdout + r.stderr
    # The wording changed with C31-R-statements-loop: a round goes again only for a head it
    # has NOT already recorded, so it reports what main GAINED. The behaviour this case
    # exists for is unchanged and is asserted below.
    assert "during round" in out and "checking the new head" in out, (
        "the run did not notice the move", out[-500:])
    rows = [x for x in json.loads((root / "www/statements/mochi.json").read_text())
            if not x.get("checking")]
    checked = [x.get("at") for x in rows]
    assert 1786 in checked, ("the first head was not checked", checked)
    assert 1787 in checked, ("the head that arrived during the run was never checked", checked)


def survives_a_restart(script, root, bindir, state):
    # A deploy restarts mochid under a running check, and the one `mochi log` that lands
    # in the gap used to fail the whole verdict with 'mochi log failed (exit 1)' -- it was
    # re-run by hand after every deploy. The checker now waits and tries again for about a
    # minute, so a restart costs a pause rather than a red verdict.
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0, FAIL_LOG_FIRST=2)
    out = r.stdout + r.stderr
    assert r.returncode == 0, ("a restart still reddened the run", r.returncode, out[-400:])
    assert "the daemon may be restarting" in out, ("the run did not say it waited", out[-400:])
    assert json.loads((state / "green.json").read_text())["at"] == 1786, \
        ("green did not advance after the daemon came back", out[-400:])


def a_refusal_is_not_waited_out(script, root, bindir, state):
    # The distinction that keeps the retry honest: a log that ANSWERS with an exit code
    # (an unknown head, a refusal) is not a restart, and must fail as promptly as before
    # -- statement_check_test's unknown-head case has a 30s budget and the restart wait
    # is 60s, so conflating the two hangs it.
    started = time.monotonic()
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0, REFUSE_LOG=1)
    took = time.monotonic() - started
    assert r.returncode != 0, "a refusing log should fail the run"
    assert took < 20, ("a refusing log was waited out for %.0fs as if it were a restart" % took)
    assert "the daemon may be restarting" not in (r.stdout + r.stderr), \
        "a refusing log was treated as a restart"


def main():
    case("green is published for clients", published_green)
    case("a refusing log is not waited out", a_refusal_is_not_waited_out)
    case("a restart during the run costs a pause, not a red verdict", survives_a_restart)
    case("a run reruns when the log moved during it", reruns_when_the_log_moved)
    case("an unconfirmable head stays green and does not advance it", unconfirmed_is_not_red)
    case("a failing head is named with its reason", failing_head_is_named)


def restart_during_checkout_is_retried_not_failed(script, root, bindir, state):
    """A deploy under the CHECKOUT must be waited out, not turned into a verdict.

    The retry covered `mochi log` only, so a restart during `mochi workspace new` still
    failed the run: on the box, "numbered 2022 from 2022 FAILED exit 5: mochi workspace
    failed (exit 1)" at 06:56 and again at 07:31, each re-run by hand.
    """
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0,
            FAIL_WSNEW_FIRST=2)
    out = r.stdout + r.stderr
    assert r.returncode == 0, ("a restart under the checkout failed the run", out[-600:])
    assert "retry:" in out and "mochi workspace new failed" in out, (
        "the restart was not reported as a retry", out[-600:])
    assert "FAILED exit 5" not in out, ("a restart became a FAILED verdict", out[-600:])


def a_settled_head_is_not_rechecked(script, root, bindir, state):
    """A head with a successful verdict for the SAME context must not be checked again.

    The run re-verified every head each time, at 5-9 minutes a head, and on 2026-12-23 at
    12:01 that exhausted the 30-minute deadline: 2028, 2031 and 2032 were re-checked and
    2033 to 2035 were never reached, leaving them with no verdict for three hours.
    """
    first = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0)
    assert first.returncode == 0, first.stdout + first.stderr
    rows = [x for x in json.loads((root / "www/statements/mochi.json").read_text())
            if not x.get("checking")]
    assert [r["at"] for r in rows] == [1786], rows
    second = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0)
    assert second.returncode == 0, second.stdout + second.stderr
    after = [x for x in json.loads((root / "www/statements/mochi.json").read_text())
             if not x.get("checking")]
    assert [r["at"] for r in after] == [1786], (
        "the head was checked a second time although its verdict already covered this exact "
        "context", after)


def a_deadline_schedules_a_rerun(script, root, bindir, state):
    """A deadline must ask for another run, not go quiet: the .path unit fires on the log."""
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0,
            MOCHI_STATEMENTS_TIMEOUT_SEC="0.3", BUILD_SLEEP="3",
            INVOCATION_ID="test-invocation")   # systemd sets this for its own services
    out = r.stdout + r.stderr
    assert r.returncode == 1, (r.returncode, out[-500:])
    assert "exceeded its wall-clock deadline" in out, out[-500:]
    reruns = root / "reruns"
    assert reruns.exists(), ("the deadline scheduled no rerun", out[-800:])
    text = reruns.read_text()
    assert "mochi-statements@mochi.service" in text, text
    assert "--on-active" in text, text


if __name__ == "__main__":
    case("a settled head is not re-checked", a_settled_head_is_not_rechecked)
    case("a deadline schedules a rerun", a_deadline_schedules_a_rerun)
    case("a restart under the checkout is a retry, not a failed verdict",
         restart_during_checkout_is_retried_not_failed)
    main()
    sys.exit(report("statement_green_test", 9))
