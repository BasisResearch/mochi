import Mochi.Impl.Fast.Proof.StoreSubmit

/-!
# The fast store's bookkeeping invariant

`Inv st`:

* every change is stored once, in `storeOrder`, under its own id; the per
  change caches (`treeIds`, `lineOps`, `treeOps`) are its edits at each key,
  the tree ops with the pasts the expansion gives them;
* each change's ancestor set is its dependencies and their ancestors, all
  submitted before it (so never itself);
* every line op is registered in the `Env` under its id, with its change and
  its position at its key; op ids are unique across the store and below
  `nextId`, change ids below `nextChange`;
* landed changes: `main` and `mainSet` agree, dependencies and ancestors of a
  landed change are landed, and every landed change is a frontier change or
  an ancestor of one;
* the head holds exactly the ops of the landed changes at each key, a landed
  change's snapshot exactly the ops of it and its ancestors; line snapshots
  are canonical with distinct ops, tree snapshots have a faithful index and
  distinct ids;
* `headIs = some h`: the head is `h`'s snapshot.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

namespace FState

/-- The compact edits of change `c`. -/
def eds (st : FState) (c : ChangeId) : List CEdit := ((st.changes[c]?).map (·.edits)).getD []

/-- Every op id of the store, change by change. -/
def allIds (st : FState) : List Nat := st.storeOrder.toList.flatMap fun c => (st.eds c).map (·.id)

/-- Every id the store uses (for `nextId`). -/
def allUsed (st : FState) : List Nat :=
  st.storeOrder.toList.flatMap fun c => ((st.changes[c]?).map FState.idsOf).getD []

/-- The ops (as ids) of change `c` at key `p`. -/
def idsAt (st : FState) (c : ChangeId) : Path → List Nat
  | [] => ((st.treeOps.getD c #[]).toList).map (·.id)
  | p => st.lineIds c p

/-- The op ids of a fast snapshot at key `p`. -/
def frcIds : Path → FRC → List Nat
  | [], r => r.treeOps.toList.map (·.id)
  | _ :: _, r => r.asLines.ops

/-- A fast snapshot at key `p` is well formed. -/
def SnapOK (E : Env) : Path → FRC → Prop
  | [], r => r.TOK ∧ (r.treeOps.toList.map (·.id)).Nodup
  | _ :: _, r => FL.Canon E r.asLines ∧ r.asLines.ops.Nodup

structure Inv (st : FState) : Prop where
  ordNodup : st.storeOrder.toList.Nodup
  ordMem : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true
  chgId : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → o.id = c
  treeIds : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → st.treeIds.getD c [] = (atKey o.edits []).map (·.id)
  lineIds : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → ∀ k ks,
    st.lineIds c (k :: ks) = (atKey o.edits (k :: ks)).map (·.id)
  treeOps : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o →
    (st.treeOps.getD c #[]).toList = treeExp (st.base c []) (atKey o.edits [])
  lineKeys : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → ∀ p,
    p ∈ (st.lineOps.getD c []).map (·.1) ↔ p ≠ [] ∧ p ∈ o.edits.map (·.key)
  ancReg : ∀ c a, a ∈ st.env.anc.getD c {} → st.changes.contains a = true
  ancNone : ∀ c a, st.changes.contains c = false → a ∉ st.env.anc.getD c {}
  ancIrr : ∀ c, c ∉ st.env.anc.getD c {}
  ancEq : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → ∀ a,
    a ∈ st.env.anc.getD c {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {}
  envWF : st.env.WF
  opsReg : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → ∀ k ks, ∀ j (h : j < (atKey o.edits (k :: ks)).length),
    st.env.ops[((atKey o.edits (k :: ks))[j]).id]? =
      some ⟨((atKey o.edits (k :: ks))[j]).id, ((atKey o.edits (k :: ks))[j]).lraw, c, j⟩
  opsChg : ∀ i co, st.env.ops[i]? = some co → st.changes.contains co.chg = true ∧
    ∃ o, st.changes[co.chg]? = some o ∧ ∃ k ks, i ∈ (atKey o.edits (k :: ks)).map (·.id)
  idsNodup : st.allIds.Nodup
  nextId : st.nextId = st.allUsed.foldl max 0 + 1
  nextChange : st.nextChange = st.storeOrder.toList.foldl max 0 + 1
  mainNodup : st.main.toList.Nodup
  mainSet : ∀ c, st.mainSet.contains c = true ↔ c ∈ st.main.toList
  mainReg : ∀ c ∈ st.main.toList, st.changes.contains c = true
  mainDeps : ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → ∀ d ∈ o.deps, d ∈ st.main.toList
  mainAnc : ∀ c ∈ st.main.toList, ∀ a ∈ st.env.anc.getD c {}, a ∈ st.main.toList
  cover : ∀ c ∈ st.main.toList, ∃ f ∈ st.frontier, c = f ∨ c ∈ st.env.anc.getD f {}
  snapKeys : ∀ i, st.snaps.contains i = true → i ∈ st.main.toList
  headIds : ∀ p x, x ∈ frcIds p (st.head.get p) ↔ ∃ c ∈ st.main.toList, x ∈ st.idsAt c p
  snapIds : ∀ i ∈ st.main.toList, ∀ p x, x ∈ frcIds p (st.snapAt i p) ↔
    ∃ c, (c = i ∨ c ∈ st.env.anc.getD i {}) ∧ x ∈ st.idsAt c p
  headTree : ∀ x ∈ (st.head.get []).treeOps.toList, ∃ c, st.changes.contains c = true ∧
    x ∈ (st.treeOps.getD c #[]).toList
  snapTree : ∀ i, ∀ x ∈ (st.snapAt i []).treeOps.toList, ∃ c, st.changes.contains c = true ∧
    x ∈ (st.treeOps.getD c #[]).toList
  headOK : ∀ p, SnapOK st.env p (st.head.get p)
  snapOK : ∀ i p, SnapOK st.env p (st.snapAt i p)
  headIs : ∀ h, st.headIs = some h → h ∈ st.main.toList ∧ ∀ p, st.head.get p = st.snapAt h p

end FState

/-! ## Lists -/

theorem flatMap_nodup_eq {α β} {f : α → List β} : ∀ {L : List α}, (L.flatMap f).Nodup →
    ∀ {a b x}, a ∈ L → b ∈ L → x ∈ f a → x ∈ f b → a = b ∨ False
  | [], _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | y :: L, h, a, b, x, ha, hb, hxa, hxb => by
    rw [List.flatMap_cons] at h
    have hd := (List.nodup_append.1 h)
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact .inl (h1.trans h2.symm)
    · subst h1; exact absurd rfl (hd.2.2 x hxa x (List.mem_flatMap.2 ⟨b, h2, hxb⟩))
    · subst h2; exact absurd rfl (hd.2.2 x hxb x (List.mem_flatMap.2 ⟨a, h1, hxa⟩))
    · exact flatMap_nodup_eq hd.2.1 h1 h2 hxa hxb

theorem nodup_of_flatMap {α β} {f : α → List β} : ∀ {L : List α}, (L.flatMap f).Nodup →
    ∀ {a}, a ∈ L → (f a).Nodup
  | [], _, _, ha => absurd ha List.not_mem_nil
  | y :: L, h, a, ha => by
    rw [List.flatMap_cons] at h
    have hd := (List.nodup_append.1 h)
    rcases List.mem_cons.1 ha with h1 | h1
    · subst h1; exact hd.1
    · exact nodup_of_flatMap hd.2.1 h1

theorem atKey_sub {es : List CEdit} {p : Path} {e : CEdit} (h : e ∈ atKey es p) : e ∈ es ∧ e.key = p := by
  unfold atKey at h
  simpa using h

theorem atKey_nodup {es : List CEdit} (h : (es.map (·.id)).Nodup) (p : Path) :
    ((atKey es p).map (·.id)).Nodup :=
  List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h

namespace FState

variable {st : FState} (I : st.Inv)
include I

theorem Inv.contains_of {c : ChangeId} {o : CObj} (h : st.changes[c]? = some o) :
    st.changes.contains c = true := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl

theorem Inv.eds_of {c : ChangeId} {o : CObj} (h : st.changes[c]? = some o) : st.eds c = o.edits := by
  simp [eds, h]

theorem Inv.edits_nodup {c : ChangeId} {o : CObj} (h : st.changes[c]? = some o) :
    (o.edits.map (·.id)).Nodup := by
  have := nodup_of_flatMap I.idsNodup ((I.ordMem c).2 (I.contains_of h))
  rwa [I.eds_of h] at this

/-- Op ids are unique across the store. -/
theorem Inv.uniq {c c' : ChangeId} {o o' : CObj} {e e' : CEdit} (hc : st.changes[c]? = some o)
    (hc' : st.changes[c']? = some o') (he : e ∈ o.edits) (he' : e' ∈ o'.edits) (hid : e.id = e'.id) :
    c = c' ∧ e = e' := by
  have hcc : c = c' := by
    rcases flatMap_nodup_eq I.idsNodup ((I.ordMem c).2 (I.contains_of hc)) ((I.ordMem c').2 (I.contains_of hc'))
      (x := e.id) (by rw [I.eds_of hc]; exact List.mem_map_of_mem he)
      (by rw [I.eds_of hc', hid]; exact List.mem_map_of_mem he') with h | h
    · exact h
    · exact h.elim
  subst hcc
  rw [hc] at hc'; cases hc'
  exact ⟨rfl, SnapList.nodup_map_inj (I.edits_nodup hc) he he' hid⟩

/-- An id at a line key of a change: its position there. -/
theorem Inv.mem_lineIds {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) {k : String}
    {ks : List String} {x : Nat} (hx : x ∈ st.lineIds c (k :: ks)) :
    ∃ j, ∃ h : j < (atKey o.edits (k :: ks)).length, ((atKey o.edits (k :: ks))[j]).id = x := by
  rw [I.lineIds c o hc] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
  exact ⟨j, hj, rfl⟩

end FState

end Mochi.Impl.Fast
