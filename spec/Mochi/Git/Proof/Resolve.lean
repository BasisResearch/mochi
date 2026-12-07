import Mochi.Git.Import
import Mochi.Git.Codec

/-!
# `resolve` reads back what it checked

Lemmas for `resolve_sound` (`Lens.lean`): every resolved directory encodes to
the hash it was read from, with the store's own bytes, in git's order, and
no deeper than the fuel.
-/

namespace Mochi.Git
open Tree

theorem utf8Name_bytes {b : Bytes} {s : String} (h : utf8Name b = .ok s) : nameBytes s = b := by
  simp only [utf8Name] at h
  split at h
  · rename_i s' hs
    cases h
    simp only [String.fromUTF8?] at hs
    split at hs
    · cases hs
      simp [nameBytes, String.fromUTF8, List.data_toByteArray]
    · cases hs
  · cases h

theorem except_mapM_cons {α β ε : Type} {f : α → Except ε β} {a : α} {l : List α} {r : List β}
    (h : (a :: l).mapM f = .ok r) : ∃ b bs, f a = .ok b ∧ l.mapM f = .ok bs ∧ r = b :: bs := by
  simp only [List.mapM_cons] at h
  cases ha : f a with
  | error e => rw [ha] at h; cases h
  | ok b =>
    rw [ha] at h
    cases hl : l.mapM f with
    | error e => simp [hl] at h; cases h
    | ok bs => simp [hl] at h; cases h; exact ⟨b, bs, rfl, rfl, rfl⟩

theorem sortedBy_map {α : Type} (key : α → Bytes) : ∀ (l : List α), sortedBy key l = sortedBy id (l.map key)
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by simp only [sortedBy, List.map_cons, id]; rw [sortedBy_map key (b :: r)]; rfl

section
variable {H : HashFn} {fetch : Bytes → Option ByteArray}

/-- What one resolved entry satisfies. -/
def Good (H : HashFn) (fetch : Bytes → Option ByteArray) (k : Nat) (e : Entry) (r : String × Node) : Prop :=
  (⟨r.2.mode, nameBytes r.1, (encodeNode H r.2).1⟩ : Entry) = e ∧
  (∀ p ∈ (encodeNode H r.2).2, fetch p.1 = some p.2) ∧ r.2.Sorted ∧ r.2.depthLt k ∧ nodeKey r = e.key

theorem entries_of (k : Nat) (f : Entry → Except String (String × Node))
    (hf : ∀ e r, f e = .ok r → Good H fetch k e r) : ∀ (ents : List Entry) (es : List (String × Node)),
    ents.mapM f = .ok es →
    (encodeEntries H es).1 = ents ∧ (∀ p ∈ (encodeEntries H es).2, fetch p.1 = some p.2) ∧
    Entries.Sorted es ∧ Entries.depthLt es k ∧ es.map nodeKey = ents.map Entry.key
  | [], es, h => by simp at h; cases h; simp [encodeEntries, Entries.Sorted, Entries.depthLt]
  | e :: ents, es, h => by
    obtain ⟨r, rs, he, hrs, rfl⟩ := except_mapM_cons h
    obtain ⟨g1, g2, g3, g4, g5⟩ := hf e r he
    obtain ⟨i1, i2, i3, i4, i5⟩ := entries_of k f hf ents rs hrs
    obtain ⟨n, c⟩ := r
    simp only [encodeEntries, List.mem_append, Entries.Sorted, Entries.depthLt, List.map_cons]
    refine ⟨by rw [i1, g1], fun p hp => hp.elim (g2 p) (i2 p), ⟨g3, i3⟩, ⟨g4, i4⟩, by rw [g5, i5]⟩

theorem resolve_all (hv : Verified H fetch) : ∀ (k : Nat) (h : Bytes) (es : List (String × Node)),
    resolve H fetch k h = .ok es →
    (encodeNode H (.dir es)).1 = h ∧ (∀ p ∈ (encodeNode H (.dir es)).2, fetch p.1 = some p.2) ∧
    (Node.dir es).Sorted ∧ (Node.dir es).depthLt k
  | 0, h, es, hr => by simp [resolve] at hr
  | k + 1, h, es, hr => by
    simp only [resolve] at hr
    split at hr
    · rename_i b hb
      split at hr
      · rename_i ents hdec
        split at hr
        · rename_i hcan
          have hent := entries_of (H := H) (fetch := fetch) k _ ?_ ents es hr
          · obtain ⟨i1, i2, i3, i4, i5⟩ := hent
            have henc : (Obj.tree ents).encode = b := encode_decode hdec
            simp only [encodeNode, i1, henc, hv h b hb, List.mem_cons, Node.Sorted, Node.depthLt]
            refine ⟨trivial, ?_, ⟨?_, i3⟩, i4⟩
            · rintro p (rfl | hp)
              · exact hb
              · exact i2 p hp
            · simp only [canonical, Bool.and_eq_true] at hcan
              rw [sortedBy_map, i5, ← sortedBy_map]; exact hcan.1
          · intro e r he
            cases hn : utf8Name e.name with
            | error x => simp [hn] at he; cases he
            | ok name =>
              have hnb := utf8Name_bytes hn
              simp only [hn, bind, Except.bind] at he
              by_cases hd : e.mode = dirMode
              · simp only [hd, ite_true] at he
                cases hs : resolve H fetch k e.hash with
                | error x => simp [hs] at he
                | ok sub =>
                  simp [hs, pure, Except.pure] at he; cases he
                  obtain ⟨s1, s2, s3, s4⟩ := resolve_all hv k e.hash sub hs
                  refine ⟨?_, s2, s3, s4, ?_⟩
                  · cases e; simp_all [Node.mode]
                  · simp [nodeKey, Entry.key, hnb, hd, Node.isDir, gitKey]
              · simp only [hd, ite_false] at he
                by_cases hl : e.mode = linkMode
                · simp [hl, pure, Except.pure] at he; cases he
                  refine ⟨?_, by simp [encodeNode], trivial, trivial, ?_⟩
                  · cases e; simp_all [Node.mode, encodeNode]
                  · simp [nodeKey, Entry.key, hnb, Node.isDir, gitKey, hl, linkMode, dirMode, ascii]
                · simp only [hl, ite_false] at he
                  split at he
                  · rename_i b' hb'
                    split at he
                    · rename_i d hd'
                      simp [pure, Except.pure] at he; cases he
                      have henc : (Obj.blob d).encode = b' := encode_decode hd'
                      refine ⟨?_, ?_, trivial, trivial, ?_⟩
                      · cases e; simp_all [Node.mode, encodeNode, hv _ _ hb']
                      · simp only [encodeNode, henc, List.mem_singleton]
                        rintro p rfl; rw [hv _ _ hb']; exact hb'
                      · have : (e.mode == dirMode) = false := by simpa using hd
                        simp [nodeKey, Entry.key, hnb, Node.isDir, gitKey, this]
                    · cases he
                  · cases he
        · cases hr
      · cases hr
    · cases hr
end

end Mochi.Git
