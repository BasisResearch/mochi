import Mochi.Fields.Resolve

/-!
Brute force for C15c's typed resolution (`spec/Mochi/Fields/Resolve.lean`).

Random three-way merges of `lake-manifest.json` and `lean-toolchain`: a base,
and two sides that each bump revisions, add or drop packages, or change the
version or toolchain (often the same edit on both sides: identical bumps).
Each side is printed and read back the way the landing reads files. For every
merge the field merge is clean on:

  * `resolvedText` gives a text (it never declines on a clean merge), and
  * reading the text back gives, at every key, the independent oracle: the
    side's value where one side changed it from the base, else the base's.

When the merge conflicts, `resolvedText` gives nothing, and the oracle agrees
that some key was changed by both sides to different values.

Usage (from spec/): lake env lean --run ../tools/fields_resolve_check.lean [seed] [n]
-/

open Mochi.Fields Mochi.Fields.Resolve Mochi.Impl.Agent

structure Rng where s : UInt64

def Rng.next (r : Rng) (n : Nat) : Nat × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, ⟨s⟩)

def pkgs : List String := ["batteries", "plausible", "aesop", "mathlib"]
def revs : List String := ["aaaa", "bbbb", "cccc", "dd\\\"d", "e e", "ffff"]
def tools : List String := ["leanprover/lean4:v4.34.1", "leanprover/lean4:v4.35.0", "leanprover/lean4:v4.36.0-rc1"]

def q (s : String) : String := "\"" ++ s ++ "\""

/-- A manifest's fields: top fields, then each package's. -/
def manifest (version : Nat) (ps : List (String × String)) : Fs :=
  [(["version"], q s!"1.1.{version}"), (["name"], q "spec")] ++
  ps.flatMap fun (n, r) =>
    [(["packages", n, "name"], q n), (["packages", n, "rev"], q r),
     (["packages", n, "url"], q s!"https://github.com/x/{n}")]

def pick {α} [Inhabited α] (l : List α) (r : Rng) : α × Rng :=
  let (i, r) := r.next l.length; (l[i]!, r)

def genBase (r : Rng) : (Nat × List (String × String)) × Rng := Id.run do
  let mut r := r
  let mut ps := []
  for n in pkgs do
    let (k, r1) := r.next 3; r := r1
    if k > 0 then
      let (v, r2) := pick revs r; r := r2
      ps := ps ++ [(n, v)]
  return ((0, ps), r)

/-- One side's edit of the base (0-3 edits). -/
def genSide (b : Nat × List (String × String)) (r : Rng) : (Nat × List (String × String)) × Rng := Id.run do
  let mut (ver, ps) := b
  let mut r := r
  let (m, r1) := r.next 4; r := r1
  for _ in [0:m] do
    let (k, r2) := r.next 4; r := r2
    let (n, r3) := pick pkgs r; r := r3
    let (v, r4) := pick revs r; r := r4
    match k with
    | 0 => ver := ver + 1
    | 1 => ps := (ps.filter (·.1 != n)) ++ [(n, v)]           -- add or bump
    | 2 => ps := ps.filter (·.1 != n)                         -- drop
    | _ => ps := ps.map fun (n', v') => if n' == n then (n', v) else (n', v')
  return ((ver, ps), r)

def asRead (p : List String) (fs : Fs) : Option Fs :=
  if p == manifestPath then
    (Lake.printFields fs).bind fun cs => typedFields p (bytesOf (String.ofList cs))
  else typedFields p (bytesOf ((fs.lookup ["toolchain"]).getD "" ++ "\n"))

/-- The oracle: per key, a side's value where it changed, else the base's;
`none` (conflict) where both changed it differently. -/
def oracle (b h n : Fs) : Option (Key → Option Val) :=
  let keys := (b ++ h ++ n).map (·.1)
  if keys.any (fun k => h.lookup k != b.lookup k && n.lookup k != b.lookup k && h.lookup k != n.lookup k)
  then none
  else some fun k => if h.lookup k != b.lookup k then h.lookup k else n.lookup k

def main (args : List String) : IO UInt32 := do
  let seed := (args[0]? >>= String.toNat?).getD 0
  let n := (args[1]? >>= String.toNat?).getD 2000
  let mut r : Rng := ⟨seed.toUInt64 * 2654435761 + 1⟩
  let mut clean := 0; let mut conf := 0; let mut same := 0; let mut bad := 0; let mut skipped := 0
  for i in [0:n] do
    let man := i % 4 != 0
    let p := if man then manifestPath else toolchainPath
    let (sb, r1) := genBase r; r := r1
    let (sh, r2) := genSide sb r; r := r2
    let (sn, r3) := genSide sb r; r := r3
    let (tb, r4) := pick tools r; r := r4
    let (th, r5) := pick tools r; r := r5
    let (tn, r6) := pick tools r; r := r6
    let (k, r7) := r.next 3; r := r7
    let (sn, tn) := if k == 0 then (sh, th) else (sn, tn)      -- identical edits, a third of the time
    let fsOf := fun (s : Nat × List (String × String)) (t : String) =>
      if man then manifest s.1 s.2 else [(["toolchain"], t)]
    match asRead p (fsOf sb tb), asRead p (fsOf sh th), asRead p (fsOf sn tn) with
    | some b, some h, some nn =>
      let ops := hist3 b h nn
      let res := resolvedText p ops
      match oracle b h nn with
      | none =>
        conf := conf + 1
        if res.isSome || cleanB ops then bad := bad + 1; IO.println s!"conflict resolved: {repr b} {repr h} {repr nn}"
      | some d =>
        clean := clean + 1
        if h != b && h == nn then same := same + 1
        match res with
        | none => bad := bad + 1; IO.println s!"declined: {repr b} {repr h} {repr nn}"
        | some t =>
          match typedFields p (bytesOf t) with
          | none => bad := bad + 1
          | some fs =>
            if !((b ++ h ++ nn ++ fs).map (·.1)).all (fun key => fs.lookup key == d key) then
              bad := bad + 1; IO.println s!"wrong text: {t}"
    | _, _, _ => skipped := skipped + 1
  IO.println s!"seed {seed}: {n} merges, clean {clean} (identical edits {same}), conflicted {conf}, unreadable {skipped}, bad {bad}"
  return if bad == 0 then 0 else 1
