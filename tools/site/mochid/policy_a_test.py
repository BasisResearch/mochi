#!/usr/bin/env python3
"""POLICY-A: a meaning change is clean only when a proved equality justifies it.

Kiran's decision of 2026-12-23. The Lean half -- that a theorem really has the shape
`X = X_stock` (plainly or pointwise, either orientation) and uses standard axioms only --
is checked by `leanfacts certify` against eight compiled fixtures. This covers the
PYTHON half: the predicate every consumer reads, `clean()` in tools/validated_snapshot.py,
which is where a meaning change actually turns a head red (`tree-check` exits 0 for a
meaning-only change; `clean` is what refuses it, via `numbered_green` and the
statement checker).
"""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
import validated_snapshot as cm
from checked_history import certify_meaning, comparison, context


def ancestry_cases():
    # A joined, numbered history can contain siblings before the cutover.
    rows = [dict(id=n, deps=ds, landed=True) for n, ds in
            [(1, []), (2, [1]), (3, [1]), (4, [2, 3])]]
    head, base = comparison(rows, 2)
    assert head == dict(at=4, heads=[4], context=context([1, 2, 3, 4]))
    assert base == context([1, 2])
    branch = [rows[0], dict(rows[1], landed=False), rows[2]]
    assert comparison(branch, 1)[0]["at"] == 3
    for history, green in [(branch, 2), (rows[:-1], 1), (rows[1:], 2),
                           (rows + rows[:1], 4), (rows, True), (rows, 5),
                           (branch + rows[3:], 1), ([], 1)]:
        try:
            comparison(history, green)
        except RuntimeError:
            continue
        raise AssertionError((history, green))
    print("ancestry guard: 10 cases passed")


def verdict(**over):
    base = dict(ok=True, meaning_exact=True, statements_changed=[], spec_defs_changed=[],
                approved_changed=[], meaning_changed=[])
    base.update(over)
    return base


# Collected, not raised: every case gets its turn, so one run names every fault.
FAILED = []
# How many cases actually ran, so the summary cannot drift from the list again.
RAN = [0]


def check(name, v, expected):
    RAN[0] += 1
    got = cm.clean(v)
    if got is not expected:
        FAILED.append(name)
        print(f"  FAIL  {name}: clean() = {got}, expected {expected}: {v}")
        return
    print(f"  ok  {name}")


def main():
    ancestry_cases()
    print("POLICY-A, the python half (clean / meaning_ok):")

    # The behaviour that must not move.
    check("no change at all is clean", verdict(), True)
    check("a statement change is RED",
          verdict(statements_changed=["Mochi.pinned"]), False)
    check("a statement change is RED even with a certificate",
          verdict(statements_changed=["Mochi.pinned"], meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])]), False)
    check("a spec definition change is RED even with a certificate",
          verdict(spec_defs_changed=["Mochi.Spec.X"], meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])]), False)
    check("an approved change is RED even with a certificate",
          verdict(approved_changed=["Mochi.p"], meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])]), False)

    # What POLICY-A newly allows.
    check("a certified meaning change is clean",
          verdict(meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])]), True)
    check("two meaning changes, both certified, are clean",
          verdict(meaning_changed=["Mochi.f", "Mochi.g"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"]),
                                     dict(name="Mochi.g", stock="Mochi.g_stock",
                                          theorem="Mochi.g_eq", axioms=[])]), True)

    # What it still refuses.
    check("an uncertified meaning change is RED",
          verdict(meaning_changed=["Mochi.f"]), False)
    check("a PARTLY certified meaning change is RED",
          verdict(meaning_changed=["Mochi.f", "Mochi.g"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])]), False)
    check("an uncertified entry makes it RED even if another is certified",
          verdict(meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])],
                  meaning_uncertified=[dict(name="Mochi.g", reason="no stock definition")]), False)
    check("a certificate naming no theorem does not count",
          verdict(meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock")]), False)
    check("a certificate for a DIFFERENT declaration does not count",
          verdict(meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.other", stock="Mochi.other_stock",
                                          theorem="Mochi.other_eq", axioms=[])]), False)
    check("an imprecise fingerprint analysis cannot be certified",
          verdict(meaning_exact=False, meaning_changed=["Mochi.f"],
                  meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                          theorem="Mochi.f_eq", axioms=["propext"])]), False)
    check("a non-list meaning_changed is RED",
          verdict(meaning_changed="Mochi.f"), False)

    # numbered_green reads clean(), so a certified head is green to the validated checkout too.
    row = dict(verdict(meaning_changed=["Mochi.f"],
                       meaning_certified=[dict(name="Mochi.f", stock="Mochi.f_stock",
                                               theorem="Mochi.f_eq", axioms=["propext"])]),
               schema=2, at=7, heads=[7], checked_at=7, exit=0, context="a" * 64)
    assert not cm.numbered_green(dict(row, baseline=True))
    if cm.numbered_green(row) is not True:
        FAILED.append("a certified head is green to numbered_green")
        print("  FAIL  a certified head is NOT green to the validated checkout:", row)
    else:
        print("  ok  a certified head is green to numbered_green")
    bad = dict(row); bad.pop("meaning_certified")
    if cm.numbered_green(bad) is not False:
        FAILED.append("an uncertified head is not green to numbered_green")
        print("  FAIL  an uncertified head IS green to the validated checkout:", bad)
    else:
        print("  ok  an uncertified head is not green to numbered_green")

    # Verify that the service requires evidence for every changed definition.

    def assess(v):
        result = certify_meaning("build", v["meaning_changed"], v["meaning_causes"],
                                 _sp.run, "leanfacts", {})
        v["meaning_certified"] = result["certified"]
        v["meaning_uncertified"] = result["uncertified"]

    import subprocess as _sp

    class _Done:
        def __init__(self, out, rc=0, err=""):
            self.stdout, self.returncode, self.stderr = out, rc, err

    def fake_certify(answer):
        def run(args, **kw):
            return _Done(json.dumps(answer))
        return run

    def via(name):
        return dict(name=name, stock=name + "_stock", theorem=name + "_eq_stock",
                    axioms=["propext"])

    real_run = _sp.run
    try:
        # all causes covered -> the check is clean
        _sp.run = fake_certify({"certified": [via("Mochi.stale")], "uncertified": []})
        v = verdict(meaning_changed=["Mochi.a_eq", "Mochi.b_eq"],
                    meaning_causes={"Mochi.a_eq": ["Mochi.stale"], "Mochi.b_eq": ["Mochi.stale"]})
        assess(v)
        check("the statement service accepts a certified meaning change", v, True)

        # one cause short -> the check is still refused
        _sp.run = fake_certify({"certified": [via("Mochi.stale")],
                                "uncertified": [dict(name="Mochi.other", reason="no stock")]})
        v = verdict(meaning_changed=["Mochi.a_eq", "Mochi.b_eq"],
                    meaning_causes={"Mochi.a_eq": ["Mochi.stale"],
                                    "Mochi.b_eq": ["Mochi.stale", "Mochi.other"]})
        assess(v)
        check("the statement service refuses when one cause lacks a proved equality", v, False)

        # no attribution -> refused; silence is not a certificate
        _sp.run = fake_certify({"certified": [], "uncertified": []})
        v = verdict(meaning_changed=["Mochi.a_eq"], meaning_causes={})
        assess(v)
        check("the statement service refuses an unattributed meaning change", v, False)
    finally:
        _sp.run = real_run

    if FAILED:
        print("policy_a_test: %d case(s) FAILED: %s" % (len(FAILED), "; ".join(FAILED)))
        return 1
    print("policy_a_test: ok (%d cases)" % RAN[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
