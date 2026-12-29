#!/usr/bin/env python3
"""`leanfacts certify` accepts a proved equality to the stock definition, and nothing else.

POLICY-A (Kiran, 2026-12-23): a meaning change is allowed when the tree keeps the baseline
definition under a stable name and proves the new one equal to it, using standard axioms
only. The shape cannot be decided from `tree-nodes` output -- `FNode.stmt` is a HASH of the
elaborated type -- so `certify` loads the real environment and matches on the `Expr`, and
takes the axioms from `Lean.collectAxioms`.

This compiles a real Lean tree and runs the real checker over it. One tree, one build, one
`certify` call: the cases are independent declarations, so they cost a single Lake build
between them rather than one each.

ACCEPTED, all four forms the lead settled on:
  f  plain            `f = f_stock`
  g  pointwise        `∀ n, g n = g_stock n`             (funext, standard axioms only)
  h  symmetric        `h_stock = h`                      (Eq.symm, same guarantee)
  i  symmetric point  `∀ n, i_stock n = i n`

REFUSED, and each is a theorem that is TRUE and mentions both constants inside an `Eq` --
which is exactly what a "mentions both" or dependency-set test would wave through:
  k  partial          `k 0 = k_stock 0`                  (not the functions, one point)
  m  permuted         `∀ a b, m a b = m_stock b a`       (true here, arguments reordered)
  s  sorry            `s = s_stock` by sorry             (sorryAx)
  n  no stock         no `n_stock` in the tree at all

ACCEPTED under Kiran's decision of 2026-12-28, "conditional certify": an equality may
assume a well formed store, because an implementation that reads an index equals the one
that scans the store only when the index agrees with it.
  p  conditional       `∀ R st (hR : Rd.Agrees R st) c, p R c = p_stock R c`
  r  both invariants   the same with `FState.Inv st` as well

REFUSED, and each is why the allowlist is a list and not "any hypothesis":
  q  other hypothesis  TRUE and well shaped, but `Mochi.Other` is not admitted
  v  vacuous           `∀ (h : False), v n = v_stock n` -- would certify anything
  w  permuted under a  an admitted hypothesis does not excuse reordered arguments
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]

BASIC = '''-- The well-formedness propositions POLICY-A admits as hypotheses (Kiran
-- 2026-12-28, conditional certify). `certifiesEqUnder` matches them by NAME, so
-- the fixture declares the real names rather than importing the real tree.
structure Mochi.Foot.Rd.Agrees (R : Nat) (st : Nat) : Prop where
  ok : True
structure Mochi.Impl.Fast.FState.Inv (st : Nat) : Prop where
  ok : True
-- Not on the allowlist. A true, well-shaped equality under THIS must still be refused.
structure Mochi.Other (R : Nat) : Prop where
  ok : True

namespace Mochi

-- accepted: the plain equality
def f_stock (n : Nat) : Nat := n + 0
def f (n : Nat) : Nat := n
theorem f_eq : f = f_stock := by funext n; simp [f, f_stock]

-- accepted: pointwise over its argument
def g_stock (n : Nat) : Nat := n + 0
def g (n : Nat) : Nat := n
theorem g_eq (n : Nat) : g n = g_stock n := by simp [g, g_stock]

-- accepted: the other orientation
def h_stock (n : Nat) : Nat := n + 0
def h (n : Nat) : Nat := n
theorem h_eq : h_stock = h := by funext n; simp [h, h_stock]

-- accepted: the other orientation, pointwise
def i_stock (n : Nat) : Nat := n + 0
def i (n : Nat) : Nat := n
theorem i_eq (n : Nat) : i_stock n = i n := by simp [i, i_stock]

-- refused: TRUE, mentions both, but at one point rather than as functions
def k_stock (n : Nat) : Nat := n + 0
def k (n : Nat) : Nat := n
theorem k_eq : k 0 = k_stock 0 := by simp [k, k_stock]

-- refused: TRUE here, but the arguments are permuted
def m_stock (a b : Nat) : Nat := a + b
def m (a b : Nat) : Nat := b + a
theorem m_eq (a b : Nat) : m a b = m_stock b a := by simp [m, m_stock, Nat.add_comm]

-- refused: the right shape, proved by sorry
def s_stock (n : Nat) : Nat := n + 0
def s (n : Nat) : Nat := n
theorem s_eq : s = s_stock := by sorry

-- refused: no stock definition at all
def n (x : Nat) : Nat := x

-- accepted: the equality assumes a well formed store. `st` is a binder the
-- constant is NOT applied to, and that is allowed because `Rd.Agrees R st`
-- mentions it: it is the hypothesis's own parameter.
def p_stock (R c : Nat) : Nat := R + c + 0
def p (R c : Nat) : Nat := R + c
theorem p_eq (R st : Nat) (hR : Mochi.Foot.Rd.Agrees R st) (c : Nat) :
    p R c = p_stock R c := by simp [p, p_stock]

-- accepted: both admitted propositions at once, which is the real shape
def r_stock (R c : Nat) : Nat := R + c + 0
def r (R c : Nat) : Nat := R + c
theorem r_eq (R st : Nat) (hR : Mochi.Foot.Rd.Agrees R st) (I : Mochi.Impl.Fast.FState.Inv st)
    (c : Nat) : r R c = r_stock R c := by simp [r, r_stock]

-- refused: TRUE and well shaped, but the hypothesis is not on the allowlist
def q_stock (R c : Nat) : Nat := R + c + 0
def q (R c : Nat) : Nat := R + c
theorem q_eq (R : Nat) (hq : Mochi.Other R) (c : Nat) : q R c = q_stock R c := by
  simp [q, q_stock]

-- refused: a vacuous hypothesis would otherwise certify anything at all
def v_stock (n : Nat) : Nat := n + 0
def v (n : Nat) : Nat := n + 1
theorem v_eq (h : False) (n : Nat) : v n = v_stock n := by cases h

-- refused: an admitted hypothesis does not excuse permuted arguments
def w_stock (a b : Nat) : Nat := a + b
def w (a b : Nat) : Nat := b + a
theorem w_eq (R st : Nat) (hR : Mochi.Foot.Rd.Agrees R st) (a b : Nat) :
    w a b = w_stock b a := by simp [w, w_stock, Nat.add_comm]

end Mochi
'''

ACCEPT = ["Mochi.f", "Mochi.g", "Mochi.h", "Mochi.i", "Mochi.p", "Mochi.r"]
REFUSE = {"Mochi.k": "pointwise", "Mochi.m": "pointwise", "Mochi.s": "POLICY-A",
          "Mochi.n": "stock definition", "Mochi.q": "pointwise", "Mochi.v": "pointwise",
          "Mochi.w": "pointwise"}


def main():
    leanfacts = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "spec/.lake/build/bin/leanfacts"
    if not leanfacts.exists():
        print(f"setup: no leanfacts at {leanfacts}; build it with: cd spec && lake build leanfacts",
              file=sys.stderr)
        return 2
    if not shutil.which("lake"):
        print("setup: no lake on PATH; these cases compile a real Lean tree", file=sys.stderr)
        return 2
    leanfacts = leanfacts.resolve()

    with tempfile.TemporaryDirectory(prefix="policy-a-certify-") as tmp:
        tree = Path(tmp) / "tree"
        (tree / "Mochi").mkdir(parents=True)
        (tree / "lakefile.lean").write_text(
            "import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n")
        (tree / "lean-toolchain").write_bytes((ROOT / "spec/lean-toolchain").read_bytes())
        (tree / "Mochi.lean").write_text("import Mochi.Basic\n")
        (tree / "Mochi" / "Basic.lean").write_text(BASIC)

        build = subprocess.run(["lake", "build", "Mochi"], cwd=tree, capture_output=True,
                               text=True, timeout=1800)
        if build.returncode != 0:
            print("setup: the fixture tree did not build:\n" + build.stdout[-2000:]
                  + build.stderr[-2000:], file=sys.stderr)
            return 2

        names = ACCEPT + list(REFUSE)
        p = subprocess.run([str(leanfacts), "certify", ".", *names], cwd=tree,
                           capture_output=True, text=True, timeout=1800)
        try:
            report = json.loads(p.stdout)
        except ValueError:
            print(f"certify did not answer (exit {p.returncode}):\n{p.stdout[-800:]}"
                  f"\n{p.stderr[-800:]}", file=sys.stderr)
            return 1

        certified = {r["name"]: r for r in report.get("certified", [])}
        uncertified = {r["name"]: r for r in report.get("uncertified", [])}
        bad = []

        for n in ACCEPT:
            if n not in certified:
                bad.append(f"{n}: a proved equality was NOT accepted "
                           f"({uncertified.get(n, {}).get('reason', 'absent from the report')})")
            elif not certified[n].get("theorem"):
                bad.append(f"{n}: accepted without naming the theorem that justifies it")
        for n, phrase in REFUSE.items():
            if n in certified:
                bad.append(f"{n}: ACCEPTED, but POLICY-A must refuse it "
                           f"(justified by {certified[n].get('theorem')})")
            elif n not in uncertified:
                bad.append(f"{n}: neither certified nor refused; absent from the report")
            elif phrase not in uncertified[n].get("reason", ""):
                bad.append(f"{n}: refused for the wrong reason: {uncertified[n].get('reason')}")

        # `sorry` must be named as the axiom, not merely refused for some other reason.
        if "Mochi.s" in uncertified and "sorryAx" not in uncertified["Mochi.s"].get("reason", ""):
            bad.append("Mochi.s: refused without naming sorryAx: "
                       + str(uncertified["Mochi.s"].get("reason")))
        if p.returncode != 3:
            bad.append(f"certify exited {p.returncode}; with refusals present it must exit 3")

        for n in ACCEPT:
            if n in certified:
                print(f"  ok  {n} certified by {certified[n]['theorem']} "
                      f"(axioms {certified[n].get('axioms')})")
        for n in REFUSE:
            if n in uncertified:
                print(f"  ok  {n} refused: {uncertified[n]['reason'][:88]}")

        if bad:
            print("REPRODUCED: " + "; ".join(bad))
            return 1
    print("policy_a_certify_test: ok (%d accepted, %d refused, on a compiled tree)"
          % (len(ACCEPT), len(REFUSE)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
