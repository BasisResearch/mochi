import Mochi.Git.Lens

/-!
# GetPut: export, then import, gives the Mochi tree back

The other half of the lens. Exporting a node writes git objects; reading them
back with `resolve` gives the same node, and so `importTree` gives the same
Mochi tree, whenever the node is one git can store: directories in git's
order, names git accepts, modes that match their content, sizes in range,
hashes of the right length, and no two different exported objects with the
same hash (the one assumption about SHA-1 or SHA-256; collisions among the
objects of one tree have never been seen).
-/

namespace Mochi.Git

/-- The objects an export writes, as a store. -/
def objStore (objs : List (Bytes × ByteArray)) (h : Bytes) : Option ByteArray :=
  (objs.find? (·.1 == h)).map (·.2)

mutual
/-- A node git can store. -/
def Node.Storable (H : HashFn) : Node → Prop
  | .file m (.blob d) => m ≠ dirMode ∧ m ≠ linkMode ∧ 0x20 ∉ m ∧ d.size < 10 ^ 20
  | .file m (.gitlink h) => m = linkMode ∧ h.length = H.len
  | .dir es => sortedBy nodeKey es = true ∧ Entries.Storable H es ∧
      (encodeTree (encodeEntries H es).1).length < 10 ^ 20

def Entries.Storable (H : HashFn) : List (String × Node) → Prop
  | [] => True
  | (n, c) :: r => validName (nameBytes n) = true ∧ c.Storable H ∧ Entries.Storable H r
end

/-! ### Lemmas -/

theorem toByteArray_data_toList (bs : ByteArray) : bs.data.toList.toByteArray = bs := by
  apply ByteArray.ext
  rw [List.data_toByteArray, Array.toArray_toList]

theorem utf8Name_nameBytes (n : String) : utf8Name (nameBytes n) = .ok n := by
  simp only [utf8Name, nameBytes, toByteArray_data_toList, String.fromUTF8?]
  rw [dite_eq_left (by simpa using n.isValidUTF8)]
  rfl

theorem objStore_mem {O : List (Bytes × ByteArray)}
    (hinj : ∀ p ∈ O, ∀ q ∈ O, p.1 = q.1 → p.2 = q.2) {p : Bytes × ByteArray} (hp : p ∈ O) :
    objStore O p.1 = some p.2 := by
  unfold objStore
  cases hf : O.find? (·.1 == p.1) with
  | none =>
    exact absurd hp (by simpa using List.find?_eq_none.1 hf p)
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [beq_iff_eq] at hk
    simp [hinj q hq p hp hk]

theorem except_mapM_cons_ok {α β ε : Type} {f : α → Except ε β} {a : α} {b : β} {l : List α}
    {r : List β} (ha : f a = .ok b) (hl : l.mapM f = .ok r) : (a :: l).mapM f = .ok (b :: r) := by
  simp only [List.mapM_cons, ha, hl]; rfl

theorem dirMode_ne_linkMode : dirMode ≠ linkMode := by decide
theorem space_not_dirMode : (0x20 : UInt8) ∉ dirMode := by decide
theorem space_not_linkMode : (0x20 : UInt8) ∉ linkMode := by decide

theorem zero_not_mem_of_valid {n : Bytes} (h : validName n = true) : (0 : UInt8) ∉ n := by
  intro hm
  simp only [validName, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  have := h.1.1.2
  rw [List.contains_iff_mem.2 hm] at this
  exact absurd this (by decide)

/-- The entry an export writes for one resolved entry. -/
theorem Node.mode_ne_dir_of_file {H : HashFn} {m : Bytes} {c : Content}
    (h : (Node.file m c).Storable H) : m ≠ dirMode := by
  cases c with
  | blob d => exact h.1
  | gitlink g => rw [h.1]; exact dirMode_ne_linkMode.symm

theorem entries_wf {H : HashFn} (hlen : ∀ b, (H.digest b).length = H.len) :
    ∀ (es : List (String × Node)), Entries.Storable H es → ∀ e ∈ (encodeEntries H es).1, e.WF H.len
  | [], _ => by simp [encodeEntries]
  | (n, c) :: r, ⟨hv, hc, hr⟩ => by
    intro e he
    simp only [encodeEntries, List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨?_, zero_not_mem_of_valid hv, ?_⟩
      · cases c with
        | dir es => exact space_not_dirMode
        | file m x =>
          cases x with
          | blob d => exact hc.2.2.1
          | gitlink g => rw [Node.mode, hc.1]; exact space_not_linkMode
      · cases c with
        | dir es => simp only [encodeNode]; exact hlen _
        | file m x =>
          cases x with
          | blob d => simp only [encodeNode]; exact hlen _
          | gitlink g => simp only [encodeNode]; exact hc.2
    · exact entries_wf hlen r hr e he

theorem entries_keys {H : HashFn} :
    ∀ (es : List (String × Node)), Entries.Storable H es →
      (encodeEntries H es).1.map Entry.key = es.map nodeKey
  | [], _ => rfl
  | (n, c) :: r, ⟨_, hc, hr⟩ => by
    simp only [encodeEntries, List.map_cons, entries_keys r hr, Entry.key, nodeKey]
    congr 2
    cases c with
    | dir es => simp [Node.mode, Node.isDir]
    | file m x =>
      have := Node.mode_ne_dir_of_file hc
      simp [Node.mode, Node.isDir, this]

theorem entries_names {H : HashFn} :
    ∀ (es : List (String × Node)), Entries.Storable H es →
      ∀ e ∈ (encodeEntries H es).1, validName e.name = true
  | [], _ => by simp [encodeEntries]
  | (n, c) :: r, ⟨hv, _, hr⟩ => by
    intro e he
    simp only [encodeEntries, List.mem_cons] at he
    rcases he with rfl | he
    · exact hv
    · exact entries_names r hr e he

theorem resolve_gen {H : HashFn} (hlen : ∀ b, (H.digest b).length = H.len) {O : List (Bytes × ByteArray)}
    (hinj : ∀ p ∈ O, ∀ q ∈ O, p.1 = q.1 → p.2 = q.2) : ∀ (k : Nat) (es : List (String × Node)),
    (Node.dir es).Storable H → (Node.dir es).depthLt k → (∀ p ∈ (encodeNode H (.dir es)).2, p ∈ O) →
    resolve H (objStore O) k (encodeNode H (.dir es)).1 = .ok es
  | 0, es, _, hd, _ => by simp [Node.depthLt] at hd
  | k + 1, es, hs, hd, hO => by
    obtain ⟨hsort, hes, hbody⟩ := hs
    simp only [Node.depthLt] at hd
    have hhead : (H.digest (Obj.tree (encodeEntries H es).1).encode,
        (Obj.tree (encodeEntries H es).1).encode) ∈ O := hO _ (by simp [encodeNode])
    have hrest : ∀ p ∈ (encodeEntries H es).2, p ∈ O := fun p hp => hO p (by simp [encodeNode, hp])
    have hfetch := objStore_mem hinj hhead
    have hdec : Obj.decode H.len (Obj.tree (encodeEntries H es).1).encode
        = some (.tree (encodeEntries H es).1) :=
      decode_encode ⟨hbody, entries_wf hlen es hes⟩
    have hcan : canonical (encodeEntries H es).1 = true := by
      simp only [canonical, Bool.and_eq_true, List.all_eq_true]
      exact ⟨by rw [sortedBy_map, entries_keys es hes, ← sortedBy_map]; exact hsort,
        entries_names es hes⟩
    simp only [encodeNode]
    simp only at hfetch
    rw [resolve, hfetch]
    simp only [hdec, hcan, ite_true]
    clear hsort hbody hhead hfetch hdec hcan hO
    induction es with
    | nil => rfl
    | cons e r ih =>
      obtain ⟨n, c⟩ := e
      obtain ⟨hv, hc, hr⟩ := hes
      simp only [Entries.depthLt] at hd
      simp only [encodeEntries, List.mem_append] at hrest
      simp only [encodeEntries]
      refine except_mapM_cons_ok ?_ (ih hd.2 hr (fun p hp => hrest p (.inr hp)))
      simp only [utf8Name_nameBytes, bind, Except.bind]
      cases c with
      | dir sub =>
        simp only [Node.mode, ite_true]
        rw [resolve_gen hlen hinj k sub hc hd.1 (fun p hp => hrest p (.inl hp))]
        rfl
      | file m x =>
        have hm := Node.mode_ne_dir_of_file hc
        simp only [Node.mode, hm, ite_false]
        cases x with
        | gitlink g =>
          simp only [encodeNode, hc.1, ite_true]; rfl
        | blob d =>
          have hml : m ≠ linkMode := hc.2.1
          simp only [hml, ite_false, encodeNode]
          have hmem : (H.digest (Obj.blob d).encode, (Obj.blob d).encode) ∈ O :=
            hrest _ (.inl (by simp [encodeNode]))
          rw [objStore_mem hinj hmem]
          have hdb : Obj.decode H.len (Obj.blob d).encode = some (.blob d) :=
            decode_encode ⟨by simpa [Obj.body] using hc.2.2.2, trivial⟩
          simp only [hdb]; rfl

mutual
theorem Node.sorted_of_storable {H : HashFn} : ∀ (c : Node), c.Storable H → c.Sorted
  | .file .., _ => trivial
  | .dir es, hs => ⟨hs.1, Entries.sorted_of_storable es hs.2.1⟩
theorem Entries.sorted_of_storable {H : HashFn} : ∀ (es : List (String × Node)),
    Entries.Storable H es → Entries.Sorted es
  | [], _ => trivial
  | (_, c) :: r, hs => ⟨Node.sorted_of_storable c hs.2.1, Entries.sorted_of_storable r hs.2.2⟩
end

/-- GetPut, at the level of nodes: reading an export back with `resolve`
gives the node. -/
theorem resolve_encodeNode {H : HashFn} (hlen : ∀ b, (H.digest b).length = H.len) {k : Nat}
    {es : List (String × Node)} (hs : (Node.dir es).Storable H) (hd : (Node.dir es).depthLt k)
    (hinj : ∀ p ∈ (encodeNode H (.dir es)).2, ∀ q ∈ (encodeNode H (.dir es)).2, p.1 = q.1 → p.2 = q.2) :
    resolve H (objStore (encodeNode H (.dir es)).2) k (encodeNode H (.dir es)).1 = .ok es :=
  resolve_gen hlen hinj k es hs hd (fun _ hp => hp)


/-- GetPut: export a Mochi tree made by the import, import the result, and
the Mochi tree comes back unchanged. -/
theorem get_put {H : HashFn} (hlen : ∀ b, (H.digest b).length = H.len) {k : Nat}
    {es : List (String × Node)} (hs : (Node.dir es).Storable H) (hd : (Node.dir es).depthLt k)
    {h : Bytes} {objs : List (Bytes × ByteArray)} (he : exportTree H k (toSnap 0 es) = some (h, objs))
    (hinj : ∀ p ∈ objs, ∀ q ∈ objs, p.1 = q.1 → p.2 = q.2) :
    importTree H (objStore objs) k h = .ok (toSnap 0 es) := by
  have hx : encodeNode H (.dir es) = (h, objs) := by
    have := he
    rw [exportTree, exportFast_eq, exportDir_toSnap (Node.sorted_of_storable _ hs) hd,
      Option.map_some] at this
    exact Option.some.inj this
  have h1 : h = (encodeNode H (.dir es)).1 := by rw [hx]
  have h2 : objs = (encodeNode H (.dir es)).2 := by rw [hx]
  subst h1 h2
  rw [importTree, resolve_encodeNode hlen hs hd hinj]
  rfl


end Mochi.Git
