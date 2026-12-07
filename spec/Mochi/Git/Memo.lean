import Mochi.Git.Lens

/-!
# `resolve` with a cache shared across commits

Consecutive commits share most of their trees. `resolveMemo` keeps, for every
tree hash it has resolved, the node and its depth, and reuses them, so a
history import reads and decodes each distinct tree once. The cache is
trusted for nothing: `resolveMemo_sound` says that if every cached entry
satisfies what `resolve_sound` promises (`TreeOK`), so does the result, and so
does every entry of the new cache.
-/

namespace Mochi.Git

/-- What `resolve_sound` promises about a tree `h` resolved to `es`, plus a
depth bound. -/
def TreeOK (H : HashFn) (fetch : Bytes → Option ByteArray) (h : Bytes) (es : List (String × Node))
    (d : Nat) : Prop :=
  (encodeNode H (.dir es)).1 = h ∧ (∀ p ∈ (encodeNode H (.dir es)).2, fetch p.1 = some p.2) ∧
    (Node.dir es).Sorted ∧ (Node.dir es).depthLt d

/-- Tree hash ↦ (node, depth bound). -/
abbrev Cache := Std.HashMap Bytes (List (String × Node) × Nat)

def Cache.OK (H : HashFn) (fetch : Bytes → Option ByteArray) (c : Cache) : Prop :=
  ∀ h es d, c[h]? = some (es, d) → TreeOK H fetch h es d

/-- `resolve`, reusing and extending the cache. -/
def resolveMemo (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Nat → Bytes → Cache → Except String (List (String × Node) × Cache)
  | 0, _, _ => .error "tree too deep"
  | k + 1, h, cache =>
    match cache[h]? with
    | some (es, d) => if d ≤ k + 1 then .ok (es, cache) else resolveMemoMiss H fetch k h cache
    | none => resolveMemoMiss H fetch k h cache
where
  resolveMemoMiss (H : HashFn) (fetch : Bytes → Option ByteArray) (k : Nat) (h : Bytes)
      (cache : Cache) : Except String (List (String × Node) × Cache) := do
    let some b := fetch h | .error "missing tree object"
    let some (.tree es) := Obj.decode H.len b | .error "not a tree object"
    unless canonical es do .error "tree object is not canonical"
    let (out, cache) ← es.foldlM (init := ([], cache)) fun (acc, cache) e => do
      let name ← utf8Name e.name
      if e.mode = dirMode then
        let (sub, cache) ← resolveMemo H fetch k e.hash cache
        pure (acc ++ [(name, .dir sub)], cache)
      else if e.mode = linkMode then
        pure (acc ++ [(name, .file e.mode (.gitlink e.hash))], cache)
      else
        let some b := fetch e.hash | .error "missing blob object"
        let some (.blob d) := Obj.decode H.len b | .error "not a blob object"
        pure (acc ++ [(name, .file e.mode (.blob d))], cache)
    pure (out, cache.insert h (out, k + 1))

mutual
theorem Node.depthLt_mono : ∀ (n : Node) {k k' : Nat}, n.depthLt k → k ≤ k' → n.depthLt k'
  | .file .., _, _, _, _ => trivial
  | .dir es, k + 1, k' + 1, h, hk => Entries.depthLt_mono es (by simpa [Node.depthLt] using h) (by omega)
  | .dir _, 0, _, h, _ => by simp [Node.depthLt] at h
  | .dir _, _ + 1, 0, _, hk => by omega
theorem Entries.depthLt_mono : ∀ (es : List (String × Node)) {k k' : Nat}, Entries.depthLt es k → k ≤ k' →
    Entries.depthLt es k'
  | [], _, _, _, _ => trivial
  | (_, c) :: r, _, _, h, hk => ⟨Node.depthLt_mono c h.1 hk, Entries.depthLt_mono r h.2 hk⟩
end

theorem foldlM_entries {H : HashFn} {fetch : Bytes → Option ByteArray} (k : Nat)
    (F : List (String × Node) × Cache → Entry → Except String (List (String × Node) × Cache))
    (hF : ∀ acc c e r c', c.OK H fetch → F (acc, c) e = .ok (r, c') →
      ∃ x, r = acc ++ [x] ∧ c'.OK H fetch ∧ Good H fetch k e x) :
    ∀ (l : List Entry) (acc : List (String × Node)) (c : Cache) (out : List (String × Node)) (c' : Cache),
    c.OK H fetch → l.foldlM F (acc, c) = .ok (out, c') →
    ∃ rs, out = acc ++ rs ∧ c'.OK H fetch ∧ (encodeEntries H rs).1 = l ∧
      (∀ p ∈ (encodeEntries H rs).2, fetch p.1 = some p.2) ∧ Entries.Sorted rs ∧
      Entries.depthLt rs k ∧ rs.map nodeKey = l.map Entry.key
  | [], acc, c, out, c', hc, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, hc, rfl, by simp [encodeEntries], trivial, trivial, rfl⟩
  | e :: l, acc, c, out, c', hc, h => by
    rw [List.foldlM_cons] at h
    cases hFe : F (acc, c) e with
    | error x => rw [hFe] at h; cases h
    | ok rc =>
      obtain ⟨r, c₁⟩ := rc
      rw [hFe] at h
      obtain ⟨x, rfl, hc₁, g1, g2, g3, g4, g5⟩ := hF acc c e r c₁ hc hFe
      obtain ⟨rs, rfl, hc', i1, i2, i3, i4, i5⟩ := foldlM_entries k F hF l _ c₁ out c' hc₁ h
      obtain ⟨n, nd⟩ := x
      refine ⟨(n, nd) :: rs, by simp, hc', ?_, ?_, ⟨g3, i3⟩, ⟨g4, i4⟩, by simp [g5, i5]⟩
      · simp only [encodeEntries, i1, g1]
      · simp only [encodeEntries, List.mem_append]
        intro p hp; exact hp.elim (g2 p) (i2 p)

theorem cacheOK_insert {H : HashFn} {fetch : Bytes → Option ByteArray} {c : Cache} (hc : c.OK H fetch)
    {h : Bytes} {es : List (String × Node)} {d : Nat} (hg : TreeOK H fetch h es d) :
    Cache.OK H fetch (c.insert h (es, d)) := by
  intro h' es' d' hh
  rw [Std.HashMap.getElem?_insert] at hh
  split at hh
  · rename_i e; cases hh; rw [beq_iff_eq] at e; subst e; exact hg
  · exact hc h' es' d' hh

theorem resolveMemo_sound {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {k : Nat} {h : Bytes} {cache cache' : Cache} {es : List (String × Node)} (hc : cache.OK H fetch)
    (hr : resolveMemo H fetch k h cache = .ok (es, cache')) :
    TreeOK H fetch h es k ∧ cache'.OK H fetch := by
  induction k generalizing h cache cache' es with
  | zero => simp [resolveMemo] at hr
  | succ k ih =>
    have miss : ∀ {es cache'}, resolveMemo.resolveMemoMiss H fetch k h cache = .ok (es, cache') →
        TreeOK H fetch h es (k + 1) ∧ cache'.OK H fetch := by
      intro es cache' hm
      simp only [resolveMemo.resolveMemoMiss] at hm
      split at hm
      · rename_i b hb
        split at hm
        · rename_i ents hdec
          split at hm
          · rename_i hcan
            simp only [bind, Except.bind] at hm
            split at hm
            · cases hm
            · rename_i oc hfold
              obtain ⟨out, c₁⟩ := oc
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              have key := foldlM_entries (H := H) (fetch := fetch) k _ ?hF ents [] cache out c₁ hc hfold
              · obtain ⟨rs, hrs, hc₁, i1, i2, i3, i4, i5⟩ := key
                simp only [List.nil_append] at hrs
                subst hrs
                have hg : TreeOK H fetch h out (k + 1) := by
                  have henc : (Obj.tree ents).encode = b := encode_decode hdec
                  refine ⟨?_, ?_, ⟨?_, i3⟩, i4⟩
                  · simp only [encodeNode, i1, henc, hv h b hb]
                  · simp only [encodeNode, i1, henc, hv h b hb, List.mem_cons]
                    rintro p (rfl | hp)
                    · exact hb
                    · exact i2 p hp
                  · simp only [canonical, Bool.and_eq_true] at hcan
                    rw [sortedBy_map, i5, ← sortedBy_map]; exact hcan.1
                exact ⟨hg, cacheOK_insert hc₁ hg⟩
              case hF =>
                intro acc c e r c' hc he
                cases hn : utf8Name e.name with
                | error x => simp [hn, bind, Except.bind] at he
                | ok name =>
                  have hnb := utf8Name_bytes hn
                  simp only [hn, bind, Except.bind] at he
                  by_cases hd : e.mode = dirMode
                  · simp only [hd, ite_true] at he
                    cases hs : resolveMemo H fetch k e.hash c with
                    | error x => simp [hs] at he
                    | ok sc =>
                      obtain ⟨sub, c₂⟩ := sc
                      simp [hs, pure, Except.pure] at he
                      obtain ⟨rfl, rfl⟩ := he
                      obtain ⟨⟨s1, s2, s3, s4⟩, hc₂⟩ := ih hc hs
                      refine ⟨_, rfl, hc₂, ?_, s2, s3, s4, ?_⟩
                      · cases e; simp_all [Node.mode]
                      · simp [nodeKey, Entry.key, hnb, hd, Node.isDir, gitKey]
                  · simp only [hd, ite_false] at he
                    by_cases hl : e.mode = linkMode
                    · simp [hl, pure, Except.pure] at he
                      obtain ⟨rfl, rfl⟩ := he
                      refine ⟨_, rfl, hc, ?_, by simp [encodeNode], trivial, trivial, ?_⟩
                      · cases e; simp_all [Node.mode, encodeNode]
                      · simp [nodeKey, Entry.key, hnb, Node.isDir, gitKey, hl, linkMode, dirMode, ascii]
                    · simp only [hl, ite_false] at he
                      split at he
                      · rename_i b' hb'
                        split at he
                        · rename_i d hd'
                          simp [pure, Except.pure] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have henc : (Obj.blob d).encode = b' := encode_decode hd'
                          refine ⟨_, rfl, hc, ?_, ?_, trivial, trivial, ?_⟩
                          · cases e; simp_all [Node.mode, encodeNode, hv _ _ hb']
                          · simp only [encodeNode, henc, List.mem_singleton]
                            rintro p rfl; rw [hv _ _ hb']; exact hb'
                          · have : (e.mode == dirMode) = false := by simpa using hd
                            simp [nodeKey, Entry.key, hnb, Node.isDir, gitKey, this]
                        · cases he
                      · cases he
          · cases hm
        · cases hm
      · cases hm
    simp only [resolveMemo] at hr
    split at hr
    · rename_i es₀ d hcache
      split at hr
      · rename_i hdk
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨g1, g2, g3, g4⟩ := hc h es₀ d hcache
        exact ⟨⟨g1, g2, g3, Node.depthLt_mono _ g4 hdk⟩, hc⟩
      · exact miss hr
    · exact miss hr

/-- PutGet for the memoised import. -/
theorem put_get_memo {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {k : Nat} {h : Bytes} {cache cache' : Cache} {es : List (String × Node)} (hc : cache.OK H fetch)
    (hr : resolveMemo H fetch k h cache = .ok (es, cache')) :
    ∃ objs, exportTree H k (toSnap 0 es) = some (h, objs) ∧ ∀ p ∈ objs, fetch p.1 = some p.2 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := resolveMemo_sound hv hc hr
  refine ⟨(encodeNode H (.dir es)).2, ?_, h2⟩
  simp only [exportTree, exportFast_eq, exportDir_toSnap h3 h4, Option.map_some, ← h1]

end Mochi.Git
