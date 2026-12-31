#!/usr/bin/env python3
"""`approve-meaning NAME FINGERPRINT` approves ONE move of a definition and no other.

Kiran, 2026-12-30: "let's make my approval part of the code". Certification (POLICY-A) asks
for a proved equality to a `_stock` twin, which can exist only where the new definition really
is the old one. A DELIBERATE behaviour change has no such equality, so it can be justified only
by a recorded decision -- and the decision has to live in the tree, not in a baseline pointer,
or a check whose path does not cross the approving change re-derives the same meaning changes
and refuses. That is exactly how the reset at 2219 failed to carry into a join against 2216.

The fingerprint is what keeps the approval honest: it names the constant's NEW node, so a
later, different change to the same constant is not covered.

This compiles a real Lean tree in three versions of one definition and runs the real
`tree-check` over the nodes, because the fingerprint is computed from a nodes file and a
re-implementation here could pass while the shipped code was wrong.

  A -> B   the approved move          ACCEPTED with B's fingerprint
  A -> C   a DIFFERENT move of the same constant, same line   REFUSED
  A -> B   with a garbage fingerprint                         REFUSED
  A -> B   with the name but no fingerprint at all            REFUSED (the old two-word form
           must not approve a meaning change by accident)
  A -> B   where a theorem has TWO causes and one is approved  REFUSED for that theorem,
           accepted for its single-cause sibling
  A definition that the new tree deletes has no fingerprint:
  h drops its helper k          REFUSED until h's move and `k deleted` are both approved
  k only changes                REFUSED with `k deleted`
"""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]

def source(d_body, e_body):
    return f"""namespace Mochi

def d (n : Nat) : Nat := {d_body}
def e (n : Nat) : Nat := {e_body}

-- statement mentions `d` only: one cause
theorem t : d 1 = 1 := by simp [d]
-- statement mentions both: two causes when both move
theorem u : d 1 = 1 ∧ e 1 = 1 := by simp [d, e]

end Mochi
"""

def helper(k, h):
    return f"namespace Mochi\n\n{k}\ndef h (n : Nat) : Nat := {h}\n\ntheorem w : h 1 = 1 := rfl\n\nend Mochi\n"

def build_nodes(tmp, leanfacts, tag, d_body, e_body, text=None):
    tree = Path(tmp) / tag
    (tree / "Mochi").mkdir(parents=True)
    (tree / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n")
    (tree / "lean-toolchain").write_bytes((ROOT / "spec/lean-toolchain").read_bytes())
    (tree / "Mochi.lean").write_text("import Mochi.Basic\n")
    (tree / "Mochi" / "Basic.lean").write_text(text or source(d_body, e_body))
    b = subprocess.run(["lake", "build", "Mochi"], cwd=tree, capture_output=True,
                       text=True, timeout=1800)
    if b.returncode != 0:
        raise SystemExit("setup: fixture %s did not build:\n%s%s"
                         % (tag, b.stdout[-2000:], b.stderr[-2000:]))
    out = Path(tmp) / (tag + ".nodes")
    n = subprocess.run([str(leanfacts), "tree-nodes", ".", "Mochi", str(out)], cwd=tree,
                       capture_output=True, text=True, timeout=1800)
    if n.returncode != 0:
        raise SystemExit("setup: tree-nodes failed for %s:\n%s%s"
                         % (tag, n.stdout[-2000:], n.stderr[-2000:]))
    return out

def check(leanfacts, old, new, pinned):
    args = [str(leanfacts), "tree-check", str(old), str(new), str(pinned)]
    p = subprocess.run(args, capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(p.stdout)
    except ValueError:
        raise SystemExit("tree-check did not answer (exit %d):\n%s\n%s"
                         % (p.returncode, p.stdout[-800:], p.stderr[-800:]))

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
    bad = []

    with tempfile.TemporaryDirectory(prefix="approve-meaning-") as tmp:
        a = build_nodes(tmp, leanfacts, "a", "n", "n")
        b = build_nodes(tmp, leanfacts, "b", "n + 0", "n")
        c = build_nodes(tmp, leanfacts, "c", "n + 0 + 0", "n")
        be = build_nodes(tmp, leanfacts, "be", "n + 0", "n + 0")

        pin = Path(tmp) / "pinned"
        pin.write_text("")
        base = check(leanfacts, a, b, pin)
        if "Mochi.t" not in base["meaning_changed"]:
            bad.append("setup: Mochi.t is not a meaning change A->B: %s" % base["meaning_changed"])
        fps = base.get("meaning_cause_fingerprints") or {}
        fp = fps.get("Mochi.d")
        if not fp:
            bad.append("setup: no fingerprint published for Mochi.d: %s" % fps)
            print("\n".join(bad), file=sys.stderr); return 1
        print("fingerprint of Mochi.d after the move: %s" % fp)


        # 1. the approved move is accepted
        pin.write_text("approve-meaning Mochi.d %s\n" % fp)
        v = check(leanfacts, a, b, pin)
        if "Mochi.t" in v["meaning_changed"] or "Mochi.t" not in (v.get("meaning_approved") or []):
            bad.append("the approved move was not accepted: changed=%s approved=%s"
                       % (v["meaning_changed"], v.get("meaning_approved")))

        # 2. a DIFFERENT move of the same constant stays red under the same line
        v = check(leanfacts, a, c, pin)
        if "Mochi.t" not in v["meaning_changed"] or "Mochi.t" in (v.get("meaning_approved") or []):
            bad.append("a different move of the same constant was accepted: changed=%s approved=%s"
                       % (v["meaning_changed"], v.get("meaning_approved")))

        # 3. a garbage fingerprint is refused
        pin.write_text("approve-meaning Mochi.d 0000000000000000\n")
        v = check(leanfacts, a, b, pin)
        if "Mochi.t" not in v["meaning_changed"]:
            bad.append("a garbage fingerprint was accepted: changed=%s" % v["meaning_changed"])

        # 4. the two-word form must not approve a meaning change
        pin.write_text("approve Mochi.d\n")
        v = check(leanfacts, a, b, pin)
        if "Mochi.t" not in v["meaning_changed"]:
            bad.append("a plain `approve` line approved a meaning change: changed=%s"
                       % v["meaning_changed"])

        # 5. one approved cause does not clear a theorem that has two
        pin.write_text("approve-meaning Mochi.d %s\n" % fp)
        v = check(leanfacts, a, be, pin)
        if "Mochi.u" not in v["meaning_changed"]:
            bad.append("a theorem with an unapproved second cause was cleared: changed=%s approved=%s"
                       % (v["meaning_changed"], v.get("meaning_approved")))

        # 6. a deleted cause is approved by name as deleted, and only while it is gone
        old = build_nodes(tmp, leanfacts, "old", "", "", helper("def k (n : Nat) : Nat := n", "k n"))
        gone = build_nodes(tmp, leanfacts, "gone", "", "", helper("", "n"))
        moved = build_nodes(tmp, leanfacts, "moved", "", "", helper("def k (n : Nat) : Nat := n + 0", "n"))
        pin.write_text("")
        fps = check(leanfacts, old, gone, pin)["meaning_cause_fingerprints"]
        if fps.get("Mochi.k") != "deleted" or fps.get("Mochi.h") in (None, "deleted"):
            bad.append("the deleted cause is not published as deleted: %s" % fps)
        h = "approve-meaning Mochi.h %s\n" % fps.get("Mochi.h")
        for new, lines, ok in ((gone, h, False), (gone, "approve-meaning Mochi.k deleted\n", False),
                               (gone, h + "approve-meaning Mochi.k 0000000000000000\n", False),
                               (gone, h + "approve Mochi.k\n", False),
                               (gone, h + "approve-meaning Mochi.k deleted\n", True),
                               (moved, h + "approve-meaning Mochi.k deleted\n", False)):
            pin.write_text(lines)
            v = check(leanfacts, old, new, pin)
            if ("Mochi.w" in v["meaning_changed"]) == ok or ("Mochi.w" in v["meaning_approved"]) != ok:
                bad.append("deleted cause, expected %s with %r: changed=%s approved=%s"
                           % (ok, lines, v["meaning_changed"], v["meaning_approved"]))

    if bad:
        print("approve_meaning_test: %d case(s) failed" % len(bad), file=sys.stderr)
        for line in bad:
            print("  " + line, file=sys.stderr)
        return 1
    print("approve_meaning_test: 6 cases pass")
    return 0

if __name__ == "__main__":
    sys.exit(main())
