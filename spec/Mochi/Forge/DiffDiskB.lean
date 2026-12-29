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

/-!
## C16-R-disk S5: each file's hunk rows in two passes over its lines

A page's file rows were `hunkF 3 (labelsOf o p (toA t.c).toList)`: the gap buffer zipped into a
list, copied to an array and back, labelled, copied to an array again, numbered, filtered and
mapped, about six passes over every line (dead ones included) for each file a page writes.
`labA` labels the lines in one pass over the gap buffer's arrays, and `hunkA` keeps the lines
near a change in one pass over the labels (`rowsH_eq`); `stepH` is `stepP` with them
(`stepH_eq`, the same function, caches included).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT expandT)
open Mochi.Impl.LinesS (CS)

/-- One line's label (`labelsOf`'s). -/
def lab1 (ins dels : Std.HashSet Nat) (q : Nat × Bool) : Option (Nat × LineKind) :=
  if ins.contains q.1 then (if q.2 then some (q.1, .added) else none)
  else if dels.contains q.1 then some (q.1, .removed)
  else if q.2 then some (q.1, .kept) else none

theorem labelsOf_lab1 (o : CObj) (p : Path) (st : List (Nat × Bool)) :
    labelsOf o p st = st.filterMap (lab1 (insSet (expandT o) p) (delSet (expandT o) p)) := by
  unfold labelsOf lab1; rfl

/-- Push the labels of `a[i..]` (with `b`'s liveness), in order. -/
def labUp (g : Nat × Bool → Option (Nat × LineKind)) (a : Array Nat) (b : Array Bool) (i : Nat)
    (acc : Array (Nat × LineKind)) : Array (Nat × LineKind) :=
  if h : i < a.size then
    labUp g a b (i + 1) (match g (a[i], b[i]!) with | some r => acc.push r | none => acc)
  else acc
termination_by a.size - i

/-- Push the labels of `a[..j)` (with `b`'s liveness), from the last down. -/
def labDown (g : Nat × Bool → Option (Nat × LineKind)) (a : Array Nat) (b : Array Bool) :
    (j : Nat) → Array (Nat × LineKind) → Array (Nat × LineKind)
  | 0, acc => acc
  | j + 1, acc => labDown g a b j (match g (a[j]!, b[j]!) with | some r => acc.push r | none => acc)

theorem push_opt (acc : Array (Nat × LineKind)) (r : Option (Nat × LineKind)) :
    (match r with | some r => acc.push r | none => acc).toList = acc.toList ++ r.toList := by
  cases r <;> simp

theorem labUp_eq (g : Nat × Bool → Option (Nat × LineKind)) (a : Array Nat) (b : Array Bool)
    (hs : a.size = b.size) (i : Nat) (acc : Array (Nat × LineKind)) :
    (labUp g a b i acc).toList = acc.toList ++ ((a.toList.zip b.toList).drop i).filterMap g := by
  unfold labUp
  split
  · rename_i h
    rw [labUp_eq g a b hs (i + 1), push_opt]
    have hb : i < b.size := hs ▸ h
    have e : (a.toList.zip b.toList).drop i = (a[i], b[i]!) :: (a.toList.zip b.toList).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hs] at h ⊢; omega)]
      simp [getElem!_pos b i hb]
    rw [e, List.filterMap_cons]
    cases g (a[i], b[i]!) <;> simp
  · rename_i h
    have : (a.toList.zip b.toList).length ≤ i := by simp; omega
    simp [List.drop_eq_nil_of_le this]
termination_by a.size - i

theorem labDown_eq (g : Nat × Bool → Option (Nat × LineKind)) (a : Array Nat) (b : Array Bool)
    (hs : a.size = b.size) : ∀ (j : Nat) (acc : Array (Nat × LineKind)), j ≤ a.size →
    (labDown g a b j acc).toList = acc.toList ++ ((a.toList.zip b.toList).take j).reverse.filterMap g
  | 0, acc, _ => by simp [labDown]
  | j + 1, acc, hj => by
    unfold labDown
    rw [labDown_eq g a b hs j _ (by omega), push_opt]
    have hb : j < b.size := by omega
    have e : (a.toList.zip b.toList).take (j + 1) = (a.toList.zip b.toList).take j ++ [(a[j]!, b[j]!)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [getElem!_pos a j (by omega), getElem!_pos b j hb]
    rw [e, List.reverse_append, List.filterMap_append]
    cases hg : g (a[j]!, b[j]!) <;> simp [hg]

/-- `labelsOf`'s rows of a placed state, from its arrays (the zipped list when their sizes differ). -/
def labA (g : Nat × Bool → Option (Nat × LineKind)) (s : CS) : Array (Nat × LineKind) :=
  if s.pre.size = s.preL.size ∧ s.post.size = s.postL.size then
    labDown g s.post s.postL s.post.size (labUp g s.pre s.preL 0 #[])
  else ((s.ids.zip s.lv).filterMap g).toArray

theorem zip_rev (a : List Nat) (b : List Bool) (h : a.length = b.length) :
    (a.reverse.zip b.reverse) = (a.zip b).reverse := by
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.reverse_zipWith h]

theorem labA_eq (g : Nat × Bool → Option (Nat × LineKind)) (s : CS) :
    (labA g s).toList = (LinesS.CS.toA s).toList.filterMap g := by
  unfold labA LinesS.CS.toA
  split
  · rename_i h
    rw [labDown_eq g _ _ h.2 _ _ (Nat.le_refl _), labUp_eq g _ _ h.1]
    simp only [List.drop_zero, List.toList_toArray, List.take_of_length_le (by simp [h.2] : (s.post.toList.zip s.postL.toList).length ≤ s.post.size)]
    unfold LinesS.CS.ids LinesS.CS.lv
    rw [List.zip_append (by simp [h.1]), List.filterMap_append, ← zip_rev _ _ (by simp [h.2])]
    simp
  · simp

/-- Keep the lines within `ctx` of an added or removed line, from `i` on. -/
def hunkUp (ctx : Nat) (a : Array (Nat × LineKind)) (i : Nat) (acc : Array (Nat × LineKind)) :
    Array (Nat × LineKind) :=
  if h : i < a.size then hunkUp ctx a (i + 1) (if nearF ctx a i then acc.push a[i] else acc) else acc
termination_by a.size - i

theorem hunkUp_eq (ctx : Nat) (a : Array (Nat × LineKind)) (i : Nat) (acc : Array (Nat × LineKind)) :
    (hunkUp ctx a i acc).toList =
      acc.toList ++ ((a.toList.zipIdx.drop i).filter fun q => nearF ctx a q.2).map (·.1) := by
  unfold hunkUp
  split
  · rename_i h
    rw [hunkUp_eq ctx a (i + 1)]
    have e : a.toList.zipIdx.drop i = (a[i], i) :: a.toList.zipIdx.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [e, List.filter_cons]
    split <;> simp_all
  · rename_i h
    have : a.toList.zipIdx.length ≤ i := by simp; omega
    simp [List.drop_eq_nil_of_le this]
termination_by a.size - i

def hunkA (ctx : Nat) (a : Array (Nat × LineKind)) : List (Nat × LineKind) := (hunkUp ctx a 0 #[]).toList

/-- **A file's hunk rows from its placed state**: the same as before (`hunkF` of `labelsOf`). -/
theorem rowsH_eq (o : CObj) (p : Path) (s : CS) :
    hunkA 3 (labA (lab1 (insSet (expandT o) p) (delSet (expandT o) p)) s) =
      hunkF 3 (labelsOf o p (LinesS.CS.toA s).toList) := by
  unfold hunkA hunkF
  rw [hunkUp_eq, labelsOf_lab1, ← labA_eq]
  simp

/-- Each file only needs its own line ops from the change being displayed. -/
def fileWithOps (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (o : CObj) (ops : Path → List Lines.Op) (s : PCache × List (Nat × List (Nat × LineKind))) (k : Path) :
    PCache × List (Nat × List (Nat × LineKind)) :=
  match k with
  | ["f", n] => match n.toNat? with
    | some f =>
      let W := (V.ws (fileKey f)).filter fun i => i == o.id || inP i
      let r := placeK gr capP s.1 (fileKey f) W
      (r.2, match r.1 with
        | some t =>
          let ls := ops (fileKey f)
          let ins := (ls.filterMap fun x => if isIns x then some x.id else none).foldl (·.insert ·) ({} : Std.HashSet Nat)
          let del := (ls.filterMap fun x => match x.raw with | .del n => some n | _ => none).foldl (·.insert ·) ({} : Std.HashSet Nat)
          (f, hunkA 3 (labA (lab1 ins del) t.c)) :: s.2
        | none => s.2)
    | none => s
  | _ => s

/-- `filePB` with the file's rows as hunks. -/
def filePH (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (o : CObj) (e : Change R) (s : PCache × List (Nat × List (Nat × LineKind))) (k : Path) :
    PCache × List (Nat × List (Nat × LineKind)) :=
  fileWithOps V inP gr capP o (lopsAt e) s k

theorem filePH_fold (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups)
    (capP : Nat) (o : CObj) : ∀ (ks : List Path) (pc : PCache) (acc acc' : List (Nat × List (Nat × LineKind))),
      acc' = acc.map (fun x => (x.1, hunkF 3 x.2)) →
      (ks.foldl (filePH V inP gr capP o (expandT o)) (pc, acc')).1 = (ks.foldl (filePB V inP gr capP o) (pc, acc)).1 ∧
      (ks.foldl (filePH V inP gr capP o (expandT o)) (pc, acc')).2 =
        (ks.foldl (filePB V inP gr capP o) (pc, acc)).2.map (fun x => (x.1, hunkF 3 x.2))
  | [], _, _, _, h => ⟨rfl, h⟩
  | k :: ks, pc, acc, acc', h => by
    simp only [List.foldl_cons]
    have step : (filePH V inP gr capP o (expandT o) (pc, acc') k).1 = (filePB V inP gr capP o (pc, acc) k).1 ∧
        (filePH V inP gr capP o (expandT o) (pc, acc') k).2 =
          (filePB V inP gr capP o (pc, acc) k).2.map (fun x => (x.1, hunkF 3 x.2)) := by
      unfold filePH fileWithOps filePB
      split
      · rename_i n
        cases hn : n.toNat? with
        | none => simp [hn, h]
        | some f =>
          simp only [hn]
          generalize placeK gr capP pc (fileKey f) (List.filter (fun i => i == o.id || inP i) (V.ws (fileKey f))) = r
          obtain ⟨r1, r2⟩ := r
          cases r1 with
          | none => simp [h]
          | some t => simp [h]; exact rowsH_eq o (fileKey f) t.c
      · first | (split <;> simp_all) | simp_all
    obtain ⟨s1, s2⟩ := step
    have := filePH_fold V inP gr capP o ks (filePB V inP gr capP o (pc, acc) k).1
      (filePB V inP gr capP o (pc, acc) k).2 (filePH V inP gr capP o (expandT o) (pc, acc') k).2 s2
    have e1 : filePH V inP gr capP o (expandT o) (pc, acc') k =
        ((filePB V inP gr capP o (pc, acc) k).1, (filePH V inP gr capP o (expandT o) (pc, acc') k).2) := Prod.ext s1 rfl
    rw [e1]
    simpa using this

def filesDPH (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (pc : PCache) (o : CObj) : PCache × DiffL :=
  -- the page's change expanded once, not once per file
  let e : Change R := expandT o
  -- A large import used to filter every edit twice for each file.
  let groups := groupF e
  let r := (Agent.keys e).foldl (fileWithOps V inP gr capP o (fun p => groups.getD p [])) (pc, [])
  (r.1, r.2.reverse)

theorem filesDPH_eq (V : DiskV) (inP : ChangeId → Bool) (gr : ChangeId → Option Mochi.Remote.Flat.Groups)
    (capP : Nat) (pc : PCache) (o : CObj) :
    filesDPH V inP gr capP pc o = ((filesDPB V inP gr capP pc o).1, hunkRowsF 3 (filesDPB V inP gr capP pc o).2) := by
  obtain ⟨h1, h2⟩ := filePH_fold V inP gr capP o (Agent.keys (expandT o : Change R)) pc [] [] rfl
  have ops : (fun p => (groupF (expandT o : Change R)).getD p []) =
      lopsAt (expandT o : Change R) := funext (groupF_get _)
  unfold filesDPH filesDPB hunkRowsF
  simp only [ops]
  unfold filePH at h1 h2
  simp only [h1, h2, List.map_reverse]

/-- `stepP` with each file's rows as hunks in two passes. -/
def stepH (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (c : CacheS) (i : ChangeId) : CacheS × Option J :=
  match V.get i with
  | none => (c, none)
  | some o =>
    let c := preFill V cap c i o
    let inP := pb o.id
    let c1 := (needB V inP o c.pc).foldl (fillStep V cap) c
    let pc := c1.pc
    let c1 := { c1 with pc := {} }
    let fr := filesDPH V inP (grOf V c1) capP pc o
    let rows := fr.2
    let c1t := if capT ≤ c1.tn then clearT { c1 with pc := fr.1 } else { c1 with pc := fr.1 }
    let c2 := (((rowIds rows).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups).foldl (fillT V) c1t
    (c2, some (J.obj [("change", .num o.id), ("files", .arr (rows.map fun x => rowJD (txC V c2) pm x.1 x.2))]))

theorem stepH_eq : @stepH = @stepP := by
  funext V pb pm cap capT capP c i
  unfold stepH stepP
  cases V.get i with
  | none => rfl
  | some o => simp only [filesDPH_eq]

end Mochi.Forge.Site

/-!
## C16-R-disk S5: the owners' texts in two generations

The texts cache was emptied whenever it held `capT` lines, so the owners every page needs
(Cove's first change owns most of its lines) were decoded again after each emptying. `stepG`
keeps the emptied map as the old generation and takes an owner's texts from it before decoding
(`fillTG`); the next emptying drops it. Pages are the same (`stepG_out`: `stepH`'s), because a
page reads texts only through `txC`, which gives the same answer from any cache whose text maps
are right (`TOK`, `txC_tok`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Forge.Json

/-- A texts map is right: each owner's entry is its `textMap`. -/
def TOK (V : DiskV) (m : Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) : Prop :=
  ∀ i w, m[i]? = some w → (V.get i).map textMap = some w

theorem tok_empty (V : DiskV) : TOK V {} := fun i w h => by simp at h

/-- `fillT`, taking the texts from the old generation `old` when they are there. -/
def fillTG (V : DiskV) (old : Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) (c : CacheS) (i : ChangeId) :
    CacheS :=
  if c.t.contains i then c else
  match old[i]? with
  | some m => { c with t := c.t.insert i m, tn := c.tn + m.size }
  | none => fillT V c i

theorem fillT_tok (V : DiskV) (c : CacheS) (h : TOK V c.t) (i : ChangeId) : TOK V (fillT V c i).t := by
  unfold fillT
  split
  · exact h
  · split
    · rename_i m hm; exact ins_ok _ _ h i m hm
    · exact h

theorem fillTG_tok (V : DiskV) (old : Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) (ho : TOK V old)
    (c : CacheS) (h : TOK V c.t) (i : ChangeId) : TOK V (fillTG V old c i).t := by
  unfold fillTG
  split
  · exact h
  · split
    · rename_i m hm; exact ins_ok _ _ h i m (ho i m hm)
    · exact fillT_tok V c h i

theorem fillT_gp (V : DiskV) (c : CacheS) (i : ChangeId) : (fillT V c i).g = c.g ∧ (fillT V c i).pc = c.pc := by
  unfold fillT; split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem fillTG_gp (V : DiskV) (old : Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) (c : CacheS) (i : ChangeId) :
    (fillTG V old c i).g = c.g ∧ (fillTG V old c i).pc = c.pc := by
  unfold fillTG; split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact fillT_gp V c i

theorem fold_tok (f : CacheS → ChangeId → CacheS) (V : DiskV) (hf : ∀ c, TOK V c.t → ∀ i, TOK V (f c i).t) :
    ∀ (L : List ChangeId) (c : CacheS), TOK V c.t → TOK V (L.foldl f c).t
  | [], _, h => h
  | i :: L, c, h => fold_tok f V hf L (f c i) (hf c h i)

theorem fold_gp (f : CacheS → ChangeId → CacheS) (hf : ∀ c i, (f c i).g = c.g ∧ (f c i).pc = c.pc) :
    ∀ (L : List ChangeId) (c : CacheS), (L.foldl f c).g = c.g ∧ (L.foldl f c).pc = c.pc
  | [], _ => ⟨rfl, rfl⟩
  | i :: L, c => by
    obtain ⟨h1, h2⟩ := fold_gp f hf L (f c i)
    exact ⟨h1.trans (hf c i).1, h2.trans (hf c i).2⟩

theorem fillStep_t (V : DiskV) (cap : Nat) (c : CacheS) (i : ChangeId) : (fillStep V cap c i).t = c.t := by
  unfold fillStep; split
  · rfl
  · split <;> rfl

theorem foldStep_t (V : DiskV) (cap : Nat) : ∀ (L : List ChangeId) (c : CacheS), (L.foldl (fillStep V cap) c).t = c.t
  | [], _ => rfl
  | i :: L, c => (foldStep_t V cap L (fillStep V cap c i)).trans (fillStep_t V cap c i)

/-- **A line's text through the caches needs only the texts map right**. -/
theorem txC_tok {V : DiskV} {c c' : CacheS} (h : TOK V c.t) (h' : TOK V c'.t) (hs : Mochi.Disk.SortedA V.own) :
    txC V c = txC V c' := by
  funext x
  have e1 := txC_eq (c := { c with g := {}, pc := {} })
    ⟨fun i g hg => by simp at hg, h, fun p L t hp => by simp at hp⟩ hs x
  have e2 := txC_eq (c := { c' with g := {}, pc := {} })
    ⟨fun i g hg => by simp at hg, h', fun p L t hp => by simp at hp⟩ hs x
  exact e1.trans e2.symm

/-- `stepH` with the texts in two generations: the state is the cache and the old generation. -/
def stepG (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (s : CacheS × Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) (i : ChangeId) :
    (CacheS × Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) × Option J :=
  match V.get i with
  | none => (s, none)
  | some o =>
    let c := preFill V cap s.1 i o
    let inP := pb o.id
    let c1 := (needB V inP o c.pc).foldl (fillStep V cap) c
    let pc := c1.pc
    let c1 := { c1 with pc := {} }
    let fr := filesDPH V inP (grOf V c1) capP pc o
    let rows := fr.2
    let rot := capT ≤ c1.tn
    let old := if rot then c1.t else s.2
    let c1t := if rot then clearT { c1 with pc := fr.1 } else { c1 with pc := fr.1 }
    let c2 := (((rowIds rows).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups).foldl (fillTG V old) c1t
    ((c2, old), some (J.obj [("change", .num o.id), ("files", .arr (rows.map fun x => rowJD (txC V c2) pm x.1 x.2))]))

/-- **`stepG` is `stepH`**: the same page, a right cache, and a right old generation, from a
right cache and old generation. -/
theorem stepG_out (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat)
    (s : CacheS × Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) (h : CacheOK V s.1) (ho : TOK V s.2)
    (i : ChangeId) :
    CacheOK V (stepG V pb pm cap capT capP s i).1.1 ∧ TOK V (stepG V pb pm cap capT capP s i).1.2 ∧
      (stepG V pb pm cap capT capP s i).2 = (V.get i).map (entryD V pm) := by
  have hP := stepP_ok V hs pb hpb pm cap capT capP s.1 h i
  rw [← stepH_eq] at hP
  revert hP
  unfold stepG stepH
  cases hg : V.get i with
  | none => intro hP; exact ⟨h, ho, rfl⟩
  | some o =>
    simp only []
    intro hP
    -- the texts map after `preFill` and the writers' fills is right
    have h1 : TOK V ((needB V (pb o.id) o (preFill V cap s.1 i o).pc).foldl (fillStep V cap)
        (preFill V cap s.1 i o)).t := by
      rw [foldStep_t, preFill_eq V cap s.1 i o hg]
      exact fillT_tok V _ (by rw [fillStep_t]; exact h.2.1) i
    generalize (needB V (pb o.id) o (preFill V cap s.1 i o).pc).foldl (fillStep V cap)
      (preFill V cap s.1 i o) = c1 at h1 hP ⊢
    generalize filesDPH V (pb o.id) (grOf V { c1 with pc := {} }) capP c1.pc o = fr at hP ⊢
    have ht : TOK V (if capT ≤ c1.tn then clearT ({ g := c1.g, t := c1.t, tn := c1.tn, pc := fr.1 } : CacheS) else ({ g := c1.g, t := c1.t, tn := c1.tn, pc := fr.1 } : CacheS)).t := by
      split
      · exact tok_empty V
      · exact h1
    have hold : TOK V (if capT ≤ c1.tn then c1.t else s.2) := by
      split
      · exact h1
      · exact ho
    generalize (if capT ≤ c1.tn then clearT ({ g := c1.g, t := c1.t, tn := c1.tn, pc := fr.1 } : CacheS) else ({ g := c1.g, t := c1.t, tn := c1.tn, pc := fr.1 } : CacheS)) = c1t at ht hP ⊢
    generalize (if capT ≤ c1.tn then c1.t else s.2) = old at hold ⊢
    generalize (((rowIds fr.2).filterMap (Mochi.Disk.ownerOfA V.own)).eraseDups) = L at hP ⊢
    have tG := fold_tok (fillTG V old) V (fun c hc i => fillTG_tok V old hold c hc i) L c1t ht
    have tH := fold_tok (fillT V) V (fun c hc i => fillT_tok V c hc i) L c1t ht
    have gG := fold_gp (fillTG V old) (fun c i => fillTG_gp V old c i) L c1t
    have gH := fold_gp (fillT V) (fun c i => fillT_gp V c i) L c1t
    obtain ⟨hok, hj⟩ := hP
    refine ⟨⟨by rw [gG.1, ← gH.1]; exact hok.1, tG, by rw [gG.2, ← gH.2]; exact hok.2.2⟩, hold, ?_⟩
    rw [← hj, txC_tok tG tH hs]

/-- `diffsDCP` with `stepG`: what `site-disk` runs. -/
def diffsDCG (V : DiskV) (pb : ChangeId → ChangeId → Bool) (pm : Option (Std.HashMap Nat (List String)))
    (cap capT capP : Nat) (order : List ChangeId) (isMain : ChangeId → Bool) : List J :=
  ((order.filter isMain).foldl (fun (s, acc) i => let r := stepG V pb pm cap capT capP s i
    (r.1, match r.2 with | some j => j :: acc | none => acc))
    (((⟨{}, {}, 0, {}⟩ : CacheS), ({} : Std.HashMap ChangeId (Std.HashMap Nat ByteArray))), [])).2.reverse

theorem diffsDCG_go (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) :
    ∀ (L : List ChangeId) (s : CacheS × Std.HashMap ChangeId (Std.HashMap Nat ByteArray)) (acc : List J),
      CacheOK V s.1 → TOK V s.2 →
      (L.foldl (fun (s, acc) i => let r := stepG V pb pm cap capT capP s i
        (r.1, match r.2 with | some j => j :: acc | none => acc)) (s, acc)).2.reverse =
        acc.reverse ++ L.filterMap fun i => (V.get i).map (entryD V pm)
  | [], _, acc, _, _ => by simp
  | i :: L, s, acc, h, ho => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := stepG_out V hs pb hpb pm cap capT capP s h ho i
    simp only
    rw [diffsDCG_go V hs pb hpb pm cap capT capP L _ _ h1 h2, List.filterMap_cons, h3]
    cases V.get i with
    | none => rfl
    | some o => simp

/-- **The pass with two generations of texts is the pass** (`diffsDCP`'s pages). -/
theorem diffsDCG_eq (V : DiskV) (hs : Mochi.Disk.SortedA V.own) (pb : ChangeId → ChangeId → Bool)
    (hpb : ∀ i o, V.get i = some o → pb o.id = (V.past o.id).contains)
    (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (order : List ChangeId)
    (isMain : ChangeId → Bool) :
    diffsDCG V pb pm cap capT capP order isMain = diffsDCP V pb pm cap capT capP order isMain := by
  rw [diffsDCP_eq V hs pb hpb, diffsDCB_eq V pb hpb, diffsDC_eq V hs]
  unfold diffsDCG diffsD
  rw [diffsDCG_go V hs pb hpb pm cap capT capP _ _ [] (empty_okC V) (tok_empty V)]
  rfl

end Mochi.Forge.Site
