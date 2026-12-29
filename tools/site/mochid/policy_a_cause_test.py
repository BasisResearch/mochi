#!/usr/bin/env python3
"""POLICY-A by cause: a meaning change is justified by the DEFINITION behind it.

Kiran, 2026-12-28, "certify by cause". `meaning_changed` names theorems and a
theorem has no `NAME_stock` twin, so `leanfacts certify` could never clear one
and every meaning change was refused however well justified. `tree-check` now
reports `meaning_causes` -- the changed definitions in each flagged theorem's
old-environment closure -- and `certify_meaning` certifies those once each, then
clears a theorem exactly when every one of its causes is cleared.

This covers the roll-up: the two cases Kiran asked for (certified when all the
causes are covered; still refused when even one is not), plus the cases that
decide whether the gate can be fooled. The Lean half -- that a theorem really
has the shape `X = X_stock` and uses standard axioms only -- is checked by
`leanfacts certify` against its own compiled fixtures and is stubbed here.

`certify_meaning` lives inside `mochi-statement-check`, which is a shell/Python
polyglot run from a heredoc on the box and has no importable siblings there. So
the function is lifted out of the real script by source, not re-implemented: a
copy would pass while the deployed code was wrong, which is the one thing this
must not do.
"""
import ast
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "mochi-statement-check"

FAILED = []


def load_certify_meaning():
    """The real `certify_meaning`, compiled out of the deployed script."""
    src = SCRIPT.read_text()
    start = src.index("<<'PY'\n") + len("<<'PY'\n")
    body = src[start:]
    tree = ast.parse(body)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == "certify_meaning":
            seg = ast.get_source_segment(body, node)
            break
    else:
        raise SystemExit("policy_a_cause_test: no certify_meaning in " + str(SCRIPT))
    ns = {"json": json, "subprocess": _FakeSubprocess, "lf": "leanfacts",
          "lean_env": lambda build: {}, "run": _RUN}
    exec(compile(seg, str(SCRIPT), "exec"), ns)
    return ns["certify_meaning"]


class _FakeSubprocess:
    PIPE = -1


class _Completed:
    def __init__(self, stdout, returncode=0, stderr=""):
        self.stdout, self.returncode, self.stderr = stdout, returncode, stderr


# What the stubbed `leanfacts certify` will answer, set per case.
_ANSWER = {"certified": [], "uncertified": []}
_CALLS = []


def _RUN(args, **kwargs):
    """Stand in for `leanfacts certify BUILD NAME...`, recording what it was asked."""
    _CALLS.append([str(a) for a in args[3:]])
    if _ANSWER is None:
        return _Completed("not json at all", returncode=4, stderr="boom")
    return _Completed(json.dumps(_ANSWER))


def row(name, thm=None):
    return dict(name=name, stock=name + "_stock", theorem=thm or (name + "_eq_stock"),
                axioms=["propext", "Classical.choice", "Quot.sound"])


def case(name, got, want):
    if got != want:
        FAILED.append(name)
        print(f"  FAIL  {name}: {got!r} != {want!r}")
    else:
        print(f"  ok  {name}")


def main():
    global _ANSWER, _CALLS
    certify_meaning = load_certify_meaning()
    print("POLICY-A by cause (certify_meaning's roll-up):")

    # ONE definition behind many theorems: the shape this whole decision exists for.
    # Wiring the staleF narrow moved 725 theorem meanings through one changed
    # definition; before certify-by-cause that was 725 impossible certificates.
    meaning = ["Mochi.a_eq", "Mochi.b_eq", "Mochi.c_sound"]
    causes = {t: ["Mochi.stale"] for t in meaning}
    _ANSWER = {"certified": [row("Mochi.stale")], "uncertified": []}
    _CALLS = []
    r = certify_meaning("build", meaning, causes)
    case("one certified definition clears every theorem it moved",
         sorted(x["name"] for x in r["certified"]), sorted(meaning))
    case("and none is left uncertified", r["uncertified"], [])
    case("certify is asked about the DEFINITION, once, not about the theorems",
         _CALLS, [["Mochi.stale"]])
    case("the record names the justifying theorem (POLICY-A point 4)",
         [x["theorem"] for x in r["certified"]], ["Mochi.stale_eq_stock"] * 3)

    # Kiran's second case: one cause short is the whole verdict short.
    meaning = ["Mochi.a_eq", "Mochi.b_eq"]
    causes = {"Mochi.a_eq": ["Mochi.stale"],
              "Mochi.b_eq": ["Mochi.stale", "Mochi.other"]}
    _ANSWER = {"certified": [row("Mochi.stale")],
               "uncertified": [dict(name="Mochi.other", reason="no stock definition")]}
    _CALLS = []
    r = certify_meaning("build", meaning, causes)
    case("a theorem whose causes are all covered is certified",
         [x["name"] for x in r["certified"]], ["Mochi.a_eq"])
    case("a theorem with ONE uncovered cause is refused",
         [x["name"] for x in r["uncertified"]], ["Mochi.b_eq"])
    case("the refusal names the definition that is missing one",
         "Mochi.other" in r["uncertified"][0]["reason"], True)
    case("the uncertified definition is reported too",
         r["definitions_uncertified"], ["Mochi.other"])

    # A theorem nothing was attributed to must NOT pass. Silence is not a certificate,
    # and an attribution bug would otherwise read as a clean bill of health.
    _ANSWER = {"certified": [row("Mochi.stale")], "uncertified": []}
    _CALLS = []
    r = certify_meaning("build", ["Mochi.a_eq", "Mochi.orphan_eq"],
                        {"Mochi.a_eq": ["Mochi.stale"]})
    case("a theorem with no recorded cause is refused",
         [x["name"] for x in r["uncertified"]], ["Mochi.orphan_eq"])
    case("its sibling is still certified",
         [x["name"] for x in r["certified"]], ["Mochi.a_eq"])

    # No causes at all: nothing to ask about, and nothing may be cleared.
    _CALLS = []
    r = certify_meaning("build", ["Mochi.a_eq"], {})
    case("no causes at all clears nothing", r["certified"], [])
    case("and certify is not even called", _CALLS, [])

    # A definition certified with a disallowed axiom comes back uncertified from
    # `leanfacts certify`, so the theorems it moved must fall with it.
    _ANSWER = {"certified": [],
               "uncertified": [dict(name="Mochi.stale",
                                    reason="uses sorryAx, which POLICY-A does not allow")]}
    _CALLS = []
    r = certify_meaning("build", ["Mochi.a_eq"], {"Mochi.a_eq": ["Mochi.stale"]})
    case("a cause refused for its axioms refuses the theorem", r["certified"], [])
    case("and the axiom reason is carried through",
         "sorryAx" in r["uncertified"][0]["reason"], True)

    # certify not answering is not a certificate either.
    _ANSWER = None
    _CALLS = []
    r = certify_meaning("build", ["Mochi.a_eq"], {"Mochi.a_eq": ["Mochi.stale"]})
    case("certify failing to answer clears nothing", r["certified"], [])
    _ANSWER = {"certified": [], "uncertified": []}

    if FAILED:
        print("policy_a_cause_test: %d case(s) failed: %s" % (len(FAILED), ", ".join(FAILED)))
        return 1
    print("policy_a_cause_test: every case passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
