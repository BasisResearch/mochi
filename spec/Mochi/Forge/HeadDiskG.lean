import Mochi.Forge.HeadDisk
import Mochi.Forge.DiffDiskRun

/-!
# C16-R-disk S2: a key's writers through the group cache

`HeadDisk.envOfB` and `docAtB` read each writer only through its edits at the key
(`entsOf`, `idsOf`). So a writer may be given as its cached line ops at that key
(`Remote.Flat.groupC`, as S1's pages keep them) instead of decoded again per file.
-/

namespace Mochi.Forge.HeadDisk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

/-- Each writer's edits at `p` agree. -/
def SameAt (get get' : ChangeId → Option CObj) (p : Path) (W : List ChangeId) : Prop :=
  ∀ c ∈ W, (get c).map (fun o => atKey o.edits p) = (get' c).map (fun o => atKey o.edits p)

theorem entsOf_congr {get get' : ChangeId → Option CObj} {p : Path} :
    ∀ {W : List ChangeId}, SameAt get get' p W → entsOf get p W = entsOf get' p W
  | [], _ => rfl
  | c :: W, h => by
    have hc := h c (List.mem_cons_self ..)
    have ih := entsOf_congr (W := W) fun d hd => h d (List.mem_cons_of_mem _ hd)
    unfold entsOf at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, ih]
    congr 1
    cases hg : get c <;> cases hg' : get' c <;> simp_all

theorem idsOf_congr {get get' : ChangeId → Option CObj} {p : Path} {W : List ChangeId}
    (h : SameAt get get' p W) : idsOf get p W = idsOf get' p W := by
  rw [← fst_entsOf, ← fst_entsOf, entsOf_congr h]

theorem envOfB_congr {get get' : ChangeId → Option CObj} (pb : ChangeId → ChangeId → Bool) {p : Path}
    {W : List ChangeId} (h : SameAt get get' p W) : envOfB get pb p W = envOfB get' pb p W := by
  unfold envOfB; rw [entsOf_congr h]

theorem docAtB_congr {get get' : ChangeId → Option CObj} (pb : ChangeId → ChangeId → Bool) {p : Path}
    {W : List ChangeId} (h : SameAt get get' p W) : docAtB get pb p W = docAtB get' pb p W := by
  unfold docAtB; rw [envOfB_congr pb h, idsOf_congr h]

/-- Line ops at `k :: ks` as edits there. -/
def edsOf (k : String) (ks : List String) (ops : List Lines.Op) : List CEdit :=
  ops.map fun o => .line k ks o.id o.raw

theorem atKey_edsOf (k : String) (ks : List String) (ops : List Lines.Op) :
    atKey (edsOf k ks ops) (k :: ks) = edsOf k ks ops := by
  unfold atKey edsOf
  rw [List.filter_eq_self]
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨o, _, rfl⟩ := he
  simp [CEdit.key]

theorem edsOf_filterMap (k : String) (ks : List String) : ∀ es : List CEdit,
    edsOf k ks (es.filterMap fun
      | .tree _ _ => none
      | .line k' ks' i r => if k' :: ks' = k :: ks then some ⟨i, r, []⟩ else none) =
      atKey es (k :: ks)
  | [] => rfl
  | e :: es => by
    have ih := edsOf_filterMap k ks es
    unfold edsOf atKey at ih ⊢
    cases e with
    | tree i r =>
      rw [List.filterMap_cons, List.filter_cons]
      simp only [CEdit.key]
      exact ih
    | line k' ks' i r =>
      rw [List.filterMap_cons, List.filter_cons]
      by_cases h : k' :: ks' = k :: ks
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        have hb : ((k' :: ks' : Path) == k' :: ks') = true := beq_self_eq_true _
        simp only [ite_true, List.map_cons]
        rw [show (CEdit.line k' ks' i r).key = k' :: ks' from rfl, hb, ih]
        rfl
      · have hb : ((k' :: ks' : Path) == k :: ks) = false := by simpa using h
        rw [show (CEdit.line k' ks' i r).key = k' :: ks' from rfl, hb]
        simp only [h, ite_false]
        exact ih

theorem edsOf_lopsC (o : CObj) (k : String) (ks : List String) :
    edsOf k ks (Mochi.Remote.Flat.lopsC o (k :: ks)) = atKey o.edits (k :: ks) :=
  edsOf_filterMap k ks o.edits

/-- A writer from its cached groups at `k :: ks`. -/
def objOfG (i : ChangeId) (k : String) (ks : List String) (g : Mochi.Remote.Flat.Groups) : CObj :=
  ⟨i, [], [], ⟨"", ""⟩, edsOf k ks (g.getD (k :: ks) []), []⟩

/-- The writer read through the group cache, else decoded. -/
def getG (gc : Mochi.Forge.Site.GCache) (get : ChangeId → Option CObj) (k : String) (ks : List String)
    (i : ChangeId) : Option CObj :=
  match gc[i]? with
  | some g => some (objOfG i k ks g)
  | none => get i

/-- **Through a sound group cache, every writer's edits at the key are the same.** -/
theorem sameAt_getG {gc : Mochi.Forge.Site.GCache} {get : ChangeId → Option CObj}
    (h : ∀ i g, gc[i]? = some g → (get i).map Mochi.Remote.Flat.groupC = some g)
    (k : String) (ks : List String) (W : List ChangeId) : SameAt get (getG gc get k ks) (k :: ks) W := by
  intro c _
  unfold getG
  cases hc : gc[c]? with
  | none => rfl
  | some g =>
    have hg := h c g hc
    cases ho : get c with
    | none => rw [ho] at hg; cases hg
    | some o =>
      rw [ho] at hg
      have hg' : Mochi.Remote.Flat.groupC o = g := Option.some.inj hg
      simp only [Option.map_some, objOfG, ← hg', Mochi.Remote.Flat.groupC_get, edsOf_lopsC]
      unfold atKey; rw [List.filter_filter]; simp

end Mochi.Forge.HeadDisk
