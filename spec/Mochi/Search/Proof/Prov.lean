import Mochi.Search.Index

/-!
# The provenance index

`prov_build`: the provenance index maps a line id to the first change in log
order that inserted it; `info_build`: a change id to the first change with
that id's provenance. Both by induction along the log, so they hold of the
index maintained change by change (`ProvIx.add`) as of the one built at once.
-/

namespace Mochi.Search

theorem getElem?_foldl_insertIfNew (i : ChangeId) :
    ∀ (l : List Nat) (m : Std.HashMap Nat ChangeId) (y : Nat),
      (l.foldl (fun m x => m.insertIfNew x i) m)[y]? = m[y]?.or (if y ∈ l then some i else none)
  | [], m, y => by simp
  | a :: l, m, y => by
    rw [List.foldl_cons, getElem?_foldl_insertIfNew i l, Std.HashMap.getElem?_insertIfNew]
    by_cases ha : a = y
    · subst ha
      by_cases hm : a ∈ m
      · have : (m[a]?).isSome := Std.HashMap.mem_iff_isSome_getElem?.1 hm
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
        simp [hm, hv]
      · have : m[a]? = none := Std.HashMap.getElem?_eq_none hm
        simp [hm, this]
    · have : ¬ ((a == y) = true) := by simpa using ha
      simp only [this, Bool.false_eq_true, false_and, if_false, List.mem_cons, Ne.symm ha, false_or]

theorem prov_foldl (x : Nat) :
    ∀ (cs : List ChangeRec) (ix : ProvIx),
      (cs.foldl ProvIx.add ix).prov[x]? = ix.prov[x]?.or ((cs.find? (x ∈ ·.ins)).map (·.id))
  | [], ix => by simp
  | c :: cs, ix => by
    rw [List.foldl_cons, prov_foldl x cs, ProvIx.add]
    simp only [getElem?_foldl_insertIfNew, List.find?_cons]
    by_cases hx : x ∈ c.ins
    · simp only [hx, if_true, decide_true]
      cases ix.prov[x]? <;> rfl
    · simp only [hx, if_false, decide_false]
      cases ix.prov[x]? <;> rfl

theorem info_foldl (i : ChangeId) :
    ∀ (cs : List ChangeRec) (ix : ProvIx),
      (cs.foldl ProvIx.add ix).info[i]? = ix.info[i]?.or ((cs.find? (·.id == i)).map (·.info))
  | [], ix => by simp
  | c :: cs, ix => by
    rw [List.foldl_cons, info_foldl i cs, ProvIx.add]
    simp only [List.find?_cons]
    rw [Std.HashMap.getElem?_insertIfNew]
    by_cases hc : c.id = i
    · subst hc
      by_cases hm : c.id ∈ ix.info
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (Std.HashMap.mem_iff_isSome_getElem?.1 hm)
        simp [hm, hv]
      · simp [hm, Std.HashMap.getElem?_eq_none hm]
    · have : ¬ ((c.id == i) = true) := by simpa using hc
      simp only [this, Bool.false_eq_true, false_and, if_false]

theorem prov_build (cs : List ChangeRec) (x : Nat) :
    (ProvIx.build cs).prov[x]? = (cs.find? (x ∈ ·.ins)).map (·.id) := by
  rw [ProvIx.build, prov_foldl]; simp [show ({} : ProvIx).prov = {} from rfl]

theorem info_build (cs : List ChangeRec) (i : ChangeId) :
    (ProvIx.build cs).info[i]? = (cs.find? (·.id == i)).map (·.info) := by
  rw [ProvIx.build, info_foldl]; simp [show ({} : ProvIx).info = {} from rfl]

theorem find?_id_of_mem {cs : List ChangeRec} {c : ChangeRec} (hc : c ∈ cs) :
    ∃ c', cs.find? (·.id == c.id) = some c' ∧ c'.id = c.id := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    rw [List.find?_cons]
    by_cases h : d.id = c.id
    · exact ⟨d, by simp [h], h⟩
    · have : ¬ ((d.id == c.id) = true) := by simpa using h
      simp only [this]
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd rfl h
      · exact ih hc

theorem eq_of_id_eq {cs : List ChangeRec} (hid : (cs.map (·.id)).Nodup) {c c' : ChangeRec}
    (hc : c ∈ cs) (hc' : c' ∈ cs) (h : c.id = c'.id) : c = c' := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    rw [List.map_cons, List.nodup_cons] at hid
    rcases List.mem_cons.1 hc with e | t1 <;> rcases List.mem_cons.1 hc' with e' | t2
    · rw [e, e']
    · subst e; exact absurd (h ▸ List.mem_map_of_mem (f := (·.id)) t2) hid.1
    · subst e'; exact absurd (h.symm ▸ List.mem_map_of_mem (f := (·.id)) t1) hid.1
    · exact ih hid.2 t1 t2

theorem find?_id_nodup {cs : List ChangeRec} (hid : (cs.map (·.id)).Nodup) {c : ChangeRec} (hc : c ∈ cs) :
    cs.find? (·.id == c.id) = some c := by
  obtain ⟨c', h, he⟩ := find?_id_of_mem hc
  rw [h, eq_of_id_eq hid (List.mem_of_find?_eq_some h) hc he]

theorem who_build (cs : List ChangeRec) (x : Nat) :
    (ProvIx.build cs).who x = (cs.find? (x ∈ ·.ins)).bind fun c =>
      (cs.find? (·.id == c.id)).map fun c' => (c.id, c'.info) := by
  unfold ProvIx.who
  rw [prov_build]
  cases h : cs.find? (x ∈ ·.ins) with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.bind_some, info_build]
    cases h2 : cs.find? (·.id == c.id) <;> simp [h2]

end Mochi.Search
