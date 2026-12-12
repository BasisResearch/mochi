import Mochi.Forge.DiffDiskRun

/-!
# C16-R-disk S5: the diff pass with the past as ancestor bits

`step` asks each change's past only through `(V.past o.id).contains`, and `V.past` folds the
whole store order to build that set, once per change: on Cove (16,900 changes) that fold is
most of the diff pass. These copies take the past as a predicate (`inP`, `pb`): with
`inP = P.contains` they are the same functions (`needB_eq`, `filesDPB_eq`, by `rfl`), and with
`pb` answering as the past does they are `step`/`diffsDC` (`stepB_eq`, `diffsDCB_eq`), so the
ancestor bits (`Agent.pastBits`, one lookup) can stand in for the set.
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT expandT)

def needB (V : DiskV) (inP : ChangeId → Bool) (o : CObj)
    (pc : Std.HashMap Path (List ChangeId × LinesS.CS.CT)) : List ChangeId :=
  (Agent.keys (expandT o : Change R)).flatMap fun k => match k with
    | ["f", n] => match n.toNat? with
      | some f =>
        let W := (V.ws (fileKey f)).filter fun i => i == o.id || inP i
        match pc[fileKey f]? with
        | some (L, _) => if W.take L.length == L then W.drop L.length else W
        | none => W
      | none => []
    | _ => []

theorem needB_eq (V : DiskV) (P : Std.HashSet ChangeId) (o : CObj) (pc : Std.HashMap Path (List ChangeId × LinesS.CS.CT)) :
    needB V P.contains o pc = need V P o pc := rfl

def filePB (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (o : CObj) (s : PCache × List (Nat × List (Nat × LineKind))) (k : Path) :
    PCache × List (Nat × List (Nat × LineKind)) :=
  match k with
  | ["f", n] => match n.toNat? with
    | some f =>
      let W := (V.ws (fileKey f)).filter fun i => i == o.id || inP i
      let r := placeK gr capP s.1 (fileKey f) W
      (r.2, match r.1 with
        | some t => (f, labelsOf o (fileKey f) (LinesS.CS.toA t.c).toList) :: s.2
        | none => s.2)
    | none => s
  | _ => s

def filesDPB (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (pc : PCache) (o : CObj) : PCache × DiffL :=
  let r := (Agent.keys (expandT o : Change R)).foldl (filePB V inP gr capP o) (pc, [])
  (r.1, r.2.reverse)

theorem filesDPB_eq (V : DiskV) (P : Std.HashSet ChangeId) (gr : ChangeId → Option Mochi.Remote.Flat.Groups)
    (capP : Nat) (pc : PCache) (o : CObj) : filesDPB V P.contains gr capP pc o = filesDP V P gr capP pc o := rfl

/-- `step` with the past of a change `a` asked as `pb a`. -/
def stepB (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (c : CacheS) (i : ChangeId) : CacheS × Option J :=
  match V.get i with
  | none => (c, none)
  | some o =>
    let inP := pb o.id
    let c1 := (needB V inP o c.pc).foldl (fillStep V cap) c
    let pc := c1.pc
    let c1 := { c1 with pc := {} }
    let fr := filesDPB V inP (grOf V c1) capP pc o
    let rows := hunkRowsF 3 fr.2
    let c1t := if capT ≤ c1.tn then clearT { c1 with pc := fr.1 } else { c1 with pc := fr.1 }
    let c2 := (((rowIds rows).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups).foldl (fillT V) c1t
    (c2, some (J.obj [("change", .num o.id), ("files", .arr (rows.map fun x => rowJD (txC V c2) pm x.1 x.2))]))

theorem stepB_eq (V : DiskV) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (c : CacheS) (i : ChangeId) :
    stepB V pb pm cap capT capP c i = step V pm cap capT capP c i := by
  unfold stepB step
  cases hg : V.get i with
  | none => rfl
  | some o =>
    simp only []
    rw [hpb i o hg, needB_eq, filesDPB_eq]

/-- `diffsDC` with the past as `pb`: what the command runs. -/
def diffsDCB (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (order : List ChangeId) (isMain : ChangeId → Bool) : List J :=
  ((order.filter isMain).foldl (fun (c, acc) i => let r := stepB V pb pm cap capT capP c i
    (r.1, match r.2 with | some j => j :: acc | none => acc)) ((⟨{}, {}, 0, {}⟩ : CacheS), [])).2.reverse

theorem diffsDCB_eq (V : DiskV) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (order : List ChangeId)
    (isMain : ChangeId → Bool) :
    diffsDCB V pb pm cap capT capP order isMain = diffsDC V pm cap capT capP order isMain := by
  unfold diffsDCB diffsDC
  simp only [stepB_eq V pb hpb]
  rfl

/-- **The pass in parts**: run on each part of the order with its own caches, one after the other,
the pages are the pass's over the whole order. So the parts can run side by side, each from empty
caches, and their lines be written in the parts' order. -/
theorem diffsDCB_parts (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (isMain : ChangeId → Bool) :
    ∀ parts : List (List ChangeId),
      parts.flatMap (fun l => diffsDCB V pb pm cap capT capP l isMain) =
        diffsDCB V pb pm cap capT capP parts.flatten isMain
  | [] => by
    rw [diffsDCB_eq V pb hpb, diffsDC_eq V hs]; simp [diffsD]
  | l :: ls => by
    rw [List.flatMap_cons, diffsDCB_parts V hs pb hpb pm cap capT capP isMain ls, List.flatten_cons]
    simp only [diffsDCB_eq V pb hpb, diffsDC_eq V hs, diffsD, List.filter_append, List.filterMap_append]

/-- What `site-disk` runs: the main changes of the order cut into parts, each part's pages from
empty caches, written in the parts' order; they are the pass over the order. -/
theorem diffsDCB_split (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (isMain : ChangeId → Bool)
    (order : List ChangeId) (parts : List (List ChangeId)) (hp : parts.flatten = order.filter isMain) :
    parts.flatMap (fun l => diffsDCB V pb pm cap capT capP l isMain) =
      diffsDCB V pb pm cap capT capP order isMain := by
  rw [diffsDCB_parts V hs pb hpb, hp]
  simp only [diffsDCB_eq V pb hpb, diffsDC_eq V hs, diffsD, List.filter_filter, Bool.and_self]

/-- `n` parts of `l` in order, of nearly equal lengths. -/
def cutN (n : Nat) (l : List ChangeId) : List (List ChangeId) :=
  let k := (l.length + n - 1) / max n 1
  if k = 0 then [l] else go k l (l.length + 1)
where
  go (k : Nat) : List ChangeId → Nat → List (List ChangeId)
    | [], _ => []
    | _, 0 => []
    | l, f + 1 => l.take k :: go k (l.drop k) f

theorem cutN_go (k : Nat) (hk : 0 < k) : ∀ (l : List ChangeId) (f : Nat), l.length < f →
    (cutN.go k l f).flatten = l
  | [], _, _ => by simp [cutN.go]
  | x :: l, 0, h => by simp at h
  | x :: l, f + 1, h => by
    simp only [cutN.go, List.flatten_cons]
    rw [cutN_go k hk ((x :: l).drop k) f (by simp at h ⊢; omega), List.take_append_drop]

theorem cutN_flatten (n : Nat) (l : List ChangeId) : (cutN n l).flatten = l := by
  unfold cutN
  simp only []
  split
  · simp
  · rename_i h
    exact cutN_go _ (Nat.pos_of_ne_zero h) l _ (by omega)

theorem empty_okC (V : DiskV) : CacheOK V ⟨{}, {}, 0, {}⟩ :=
  ⟨fun i g h => by simp at h, fun i m h => by simp at h, fun p L t h => by simp at h⟩

/-! ### The page's own change, decoded once

A page decodes its change, and its change is also a writer of the page's files (`fillStep`
decodes it for its line ops) and the owner of the page's new lines (`fillT` decodes it for its
texts). `preFill` puts both in the caches from the decoded change: it is `fillStep` then
`fillT` (`preFill_eq`). -/

def preFill (V : DiskV) (cap : Nat) (c : CacheS) (i : ChangeId) (o : CObj) : CacheS :=
  let c := if c.g.contains i then c else
    { c with g := (if cap ≤ c.g.size then ({} : GCache) else c.g).insert i (Mochi.Remote.Flat.groupC o) }
  if c.t.contains i then c else
    let m := textMap o
    { c with t := c.t.insert i m, tn := c.tn + m.size }

theorem preFill_eq (V : DiskV) (cap : Nat) (c : CacheS) (i : ChangeId) (o : CObj) (hg : V.get i = some o) :
    preFill V cap c i o = fillT V (fillStep V cap c i) i := by
  unfold preFill fillT fillStep
  simp only [hg, Option.map_some]

/-- `stepB` with the page's change put in the caches as it is decoded. -/
def stepP (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (c : CacheS) (i : ChangeId) : CacheS × Option J :=
  match V.get i with
  | none => (c, none)
  | some o =>
    let c := preFill V cap c i o
    let inP := pb o.id
    let c1 := (needB V inP o c.pc).foldl (fillStep V cap) c
    let pc := c1.pc
    let c1 := { c1 with pc := {} }
    let fr := filesDPB V inP (grOf V c1) capP pc o
    let rows := hunkRowsF 3 fr.2
    let c1t := if capT ≤ c1.tn then clearT { c1 with pc := fr.1 } else { c1 with pc := fr.1 }
    let c2 := (((rowIds rows).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups).foldl (fillT V) c1t
    (c2, some (J.obj [("change", .num o.id), ("files", .arr (rows.map fun x => rowJD (txC V c2) pm x.1 x.2))]))

theorem stepP_eq (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (c : CacheS) (i : ChangeId) :
    stepP V pb pm cap capT capP c i = match V.get i with
      | none => (c, none)
      | some _ => stepB V pb pm cap capT capP (fillT V (fillStep V cap c i) i) i := by
  cases hg : V.get i with
  | none => unfold stepP; rw [hg]
  | some o =>
    simp only []
    rw [← preFill_eq V cap c i o hg]
    unfold stepP stepB
    rw [hg]

theorem stepP_ok (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (c : CacheS) (h : CacheOK V c)
    (i : ChangeId) :
    CacheOK V (stepP V pb pm cap capT capP c i).1 ∧
      (stepP V pb pm cap capT capP c i).2 = (V.get i).map (entryD V pm) := by
  rw [stepP_eq]
  cases hg : V.get i with
  | none => exact ⟨h, rfl⟩
  | some o =>
    simp only []
    rw [stepB_eq V pb hpb, ← hg]
    exact step_ok V hs pm cap capT capP _ (fillT_ok V _ (fillStep_ok V cap c h i) i) i

/-- The pass with `stepP`: what `site-disk` runs. -/
def diffsDCP (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (order : List ChangeId) (isMain : ChangeId → Bool) : List J :=
  ((order.filter isMain).foldl (fun (c, acc) i => let r := stepP V pb pm cap capT capP c i
    (r.1, match r.2 with | some j => j :: acc | none => acc)) ((⟨{}, {}, 0, {}⟩ : CacheS), [])).2.reverse

theorem diffsDCP_go (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) :
    ∀ (L : List ChangeId) (c : CacheS) (acc : List J), CacheOK V c →
      (L.foldl (fun (c, acc) i => let r := stepP V pb pm cap capT capP c i
        (r.1, match r.2 with | some j => j :: acc | none => acc)) (c, acc)).2.reverse =
        acc.reverse ++ L.filterMap fun i => (V.get i).map (entryD V pm)
  | [], _, acc, _ => by simp
  | i :: L, c, acc, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := stepP_ok V hs pb hpb pm cap capT capP c h i
    simp only
    rw [diffsDCP_go V hs pb hpb pm cap capT capP L _ _ h1, List.filterMap_cons, h2]
    cases V.get i with
    | none => rfl
    | some o => simp

theorem diffsDCP_eq (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (order : List ChangeId)
    (isMain : ChangeId → Bool) :
    diffsDCP V pb pm cap capT capP order isMain = diffsDCB V pb pm cap capT capP order isMain := by
  rw [diffsDCB_eq V pb hpb, diffsDC_eq V hs]
  unfold diffsDCP diffsD
  rw [diffsDCP_go V hs pb hpb pm cap capT capP _ _ [] (empty_okC V)]
  rfl

/-- `diffsDCB_split` for the pass `site-disk` runs. -/
theorem diffsDCP_split (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (isMain : ChangeId → Bool)
    (order : List ChangeId) (parts : List (List ChangeId)) (hp : parts.flatten = order.filter isMain) :
    parts.flatMap (fun l => diffsDCP V pb pm cap capT capP l isMain) =
      diffsDCP V pb pm cap capT capP order isMain := by
  simp only [diffsDCP_eq V hs pb hpb]
  exact diffsDCB_split V hs pb hpb pm cap capT capP isMain order parts hp

end Mochi.Forge.Site
