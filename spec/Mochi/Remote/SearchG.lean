import Mochi.Remote.SearchOwn

/-!
# Search owners from each change's ops grouped by key (C27-R)

`ownerAtC` still read every edit of each writer for one key (`lopsC`): the import change writes
every file, so a needle on most lines (Cove, `def`) scanned it once per file, 2.4 s. `groupC o`
groups a compact change's line ops by key in one pass (`groupC_get`: a key's entry is `lopsC o p`);
`BixG` keeps, per key, its writers with their groups (`writersOfG_get`), built once per snapshot.
`searchG_eq`: the answer is `searchC`'s for the snapshot's indexes; `readSrG_eq`: the reply is
`renderB` of `planOn`'s.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

abbrev Groups := Std.HashMap Path (List Lines.Op)

def groupStep (e : CEdit) (m : Groups) : Groups :=
  match e with
  | .tree _ _ => m
  | .line k ks i r => m.insert (k :: ks) (⟨i, r, []⟩ :: m.getD (k :: ks) [])

/-- A compact change's line ops, grouped by key. -/
def groupC (o : CObj) : Groups := o.edits.foldr groupStep {}

theorem groupStep_get (p : Path) : ∀ es : List CEdit,
    (es.foldr groupStep {}).getD p [] = match p with
      | [] => []
      | k :: ks => es.filterMap fun
        | .tree _ _ => none
        | .line k' ks' i r => if k' :: ks' = k :: ks then some ⟨i, r, []⟩ else none
  | [] => by cases p <;> simp
  | e :: es => by
    rw [List.foldr_cons]
    have ih := groupStep_get p es
    generalize hM : es.foldr groupStep {} = M at ih ⊢
    cases e with
    | tree i r =>
      rw [show groupStep (.tree i r) M = M from rfl, ih]
      cases p with
      | nil => rfl
      | cons k ks => simp only [List.filterMap_cons]
    | line k' ks' i r =>
      rw [show groupStep (.line k' ks' i r) M =
        M.insert (k' :: ks') (⟨i, r, []⟩ :: M.getD (k' :: ks') []) from rfl, Std.HashMap.getD_insert]
      cases p with
      | nil =>
        have hb : ((k' :: ks') == ([] : Path)) = false := rfl
        rw [if_neg (by simp [hb])]; exact ih
      | cons k ks =>
        simp only [List.filterMap_cons] at ih ⊢
        by_cases h : k' :: ks' = k :: ks
        · have hb : ((k' :: ks') == (k :: ks)) = true := by rw [h]; exact beq_self_eq_true _
          rw [if_pos hb, h, ih]
          simp
        · have hb : ((k' :: ks') == (k :: ks)) = false := by simpa using h
          rw [if_neg (by simp [hb]), ih]
          simp [h]

theorem groupC_get (o : CObj) (p : Path) : (groupC o).getD p [] = lopsC o p := by
  unfold groupC; rw [groupStep_get]; cases p <;> rfl

/-! ## Writers with their groups, per key -/

def insWG {α : Type} (v : α) (m : Std.HashMap Path (List α)) (k : Path) : Std.HashMap Path (List α) :=
  m.insert k (v :: m.getD k [])

theorem insWG_keys {α : Type} (v : α) (p : Path) : ∀ (ks : List Path) (m : Std.HashMap Path (List α)),
    (ks.eraseDups.foldl (insWG v) m).getD p [] = if p ∈ ks then v :: m.getD p [] else m.getD p []
  | [], m => by simp
  | k :: ks, m => by
    rw [List.eraseDups_cons, List.foldl_cons]
    have ih := insWG_keys v p (ks.filter fun b => !b == k) (insWG v m k)
    rw [ih]
    unfold insWG
    rw [Std.HashMap.getD_insert]
    by_cases hk : k = p
    · subst hk
      simp
    · have hk' : (k == p) = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ite_false, List.mem_filter, List.mem_cons]
      by_cases hp : p ∈ ks
      · have : (!p == k) = true := by simpa using fun h => hk h.symm
        simp [hp, this]
      · simp [hp, Ne.symm hk]
termination_by ks => ks.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def writersOfG (os : List CObj) : Std.HashMap Path (List (CObj × Groups)) :=
  os.foldr (fun o m => (keysOf o).foldl (insWG (o, groupC o)) m) {}

theorem writersOfG_get (p : Path) : ∀ os : List CObj,
    (writersOfG os).getD p [] =
      (os.filter fun o => o.edits.any fun e => cpath e == p).map fun o => (o, groupC o)
  | [] => by simp [writersOfG]
  | o :: os => by
    unfold writersOfG
    rw [List.foldr_cons, keysOf, insWG_keys]
    have ih := writersOfG_get p os
    unfold writersOfG at ih
    rw [ih, List.filter_cons]
    have hiff : (p ∈ o.edits.map cpath) ↔ ((o.edits.any fun e => cpath e == p) = true) := by
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq]
    by_cases hp : (o.edits.any fun e => cpath e == p) = true
    · simp [hiff.2 hp, hp]
    · have hn : p ∉ o.edits.map cpath := fun h => hp (hiff.1 h)
      simp [hn, hp]

structure BixG where
  n : Nat
  m : Nat
  W : Std.HashMap Path (List (CObj × Groups))
  mainS : Std.HashSet ChangeId

def BixG.of (st : FState) : BixG :=
  ⟨st.storeOrder.size, st.main.size, writersOfG (objsOf st), Std.HashSet.ofList st.main.toList⟩

def BixG.none : BixG := ⟨0, 0, {}, {}⟩

def BixG.fits (bg : BixG) (st : FState) : Bool := bg.n == st.storeOrder.size && bg.m == st.main.size

def writersG (bg : BixG) (p : Path) : List (CObj × Groups) :=
  (bg.W.getD p []).filter fun x => bg.mainS.contains x.1.id

theorem writersG_of (st : FState) (p : Path) :
    writersG (BixG.of st) p = (writersC (Bix.of st) p).map fun o => (o, groupC o) := by
  unfold writersG writersC BixG.of Bix.of
  simp only [writersOfG_get, writersOf_get, List.filter_map]
  rfl

def ownerAtG (ws : List (CObj × Groups)) (p : Path) : Std.HashMap Nat CObj :=
  ws.foldl (fun m x => (x.2.getD p []).foldl (ownStepC x.1) m) ∅

theorem ownerAtG_eq (os : List CObj) (p : Path) :
    ownerAtG (os.map fun o => (o, groupC o)) p = ownerAtC os p := by
  unfold ownerAtG ownerAtC
  simp only [List.foldl_map, groupC_get]

def fileHitsG (st : FState) (fl : Flat) (bg : BixG) (n : String) (x : Nat × List String) : List Views.Hit :=
  match fl.docs.getD x.1 none with
  | none => []
  | some d =>
    let ms := d.filter fun l => occursF n (lineTextF st l)
    if ms.isEmpty then [] else
    let O := ownerAtG (writersG bg (fileKey x.1)) (fileKey x.1)
    ms.filterMap fun l => O[l]?.map fun o => ⟨x.1, x.2, l, o.id⟩

theorem fileHitsG_eq (st : FState) (fl : Flat) (n : String) (x : Nat × List String) :
    fileHitsG st fl (BixG.of st) n x = fileHitsC st fl (Bix.of st) n x := by
  unfold fileHitsG fileHitsC
  simp only [writersG_of, ownerAtG_eq]
  rfl

def searchG (st : FState) (fl : Flat) (bg : BixG) (n : String) : Answer :=
  .search n ((fl.fs.getD []).filter fun x => occursF n (Cli.pathStr x.2))
    (((fl.fs.getD []).flatMap (fileHitsG st fl bg n)).map (hitOut (srcH st)))

theorem searchG_eq (st : FState) (fl : Flat) (n : String) :
    searchG st fl (BixG.of st) n = searchC st fl (Bix.of st) n := by
  have e : fileHitsG st fl (BixG.of st) n = fileHitsC st fl (Bix.of st) n := funext (fileHitsG_eq st fl n)
  unfold searchG searchC
  rw [e]

def readSrG (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bg : BixG) (bx : Bix) : ByteArray :=
  match req, S.st with
  | .forge (.search n), .ok st => sayB rt (encode (searchG st fl bg n) ++ "\n").toUTF8
  | _, _ => readSrC now rt req S fl bx

/-- **`readSrG` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readSrG_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bg : BixG) (bx : Bix)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) (hb : ∀ st, S.st = .ok st → bx = Bix.of st)
    (hg : ∀ st, S.st = .ok st → bg = BixG.of st) :
    readSrG now rt req S fl bg bx = renderB rt (planOn now req S).reply := by
  rw [← readSrC_eq now rt req S fl bx h hb]
  unfold readSrG readSrC
  split
  · rename_i n st hst
    rw [hg st hst, hb st hst, searchG_eq, hst]
  · rfl

end Mochi.Remote.Flat
