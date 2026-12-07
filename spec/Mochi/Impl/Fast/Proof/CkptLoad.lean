import Mochi.Impl.Fast.Proof.CkptState
import Mochi.Impl.Fast.Proof.CkptPeek

/-!
# Loading from a checkpoint

`CkOK O L k`: checkpoint `k` was written for files `O0`, `L0` that `O`, `L`
extend by whole frames and records (and the log grew whenever the objects
did): it covers `O0.length` and `L0.length` bytes, its `lastFrame` ends `L0`,
and it describes the state `O0`, `L0` load to. The covered log is then exactly
`L.take k.logLen`; the frame check passes but is not relied on.

`loadC_rel`: from such a checkpoint, `loadC` asks for the objects or loads a
state related to the full load.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

def CkOK (O L : Bytes) (k : Ckpt) : Prop :=
  ∃ O0 L0 B0 ps rs, O = O0 ++ frames ps ∧ L = L0 ++ writeRecords Codec.bytes rs ∧
    k.objLen = O0.length ∧ k.logLen = L0.length ∧ k.lastFrame <:+ L0 ∧ (rs = [] → ps = []) ∧
    FGood O0 L0 B0 ∧ GoodCk k B0

/-- A head file: unreadable, or a checkpoint for the current files. -/
def CkInv (O L h : Bytes) : Prop := readCkpt h = none ∨ ∃ k, readCkpt h = some k ∧ CkOK O L k

theorem writeRecords_append (rs rs' : List (Record Cli.Hash)) :
    writeRecords Codec.bytes (rs ++ rs') = writeRecords Codec.bytes rs ++ writeRecords Codec.bytes rs' := by
  simp [writeRecords, frames, List.flatMap_append]

theorem frames_append (ps ps' : List Bytes) : frames (ps ++ ps') = frames ps ++ frames ps' := by
  simp [frames, List.flatMap_append]

theorem CkOK.grow {O L : Bytes} {k : Ckpt} (h : CkOK O L k) (ps' : List Bytes) (rs' : List (Record Cli.Hash))
    (hg : rs' = [] → ps' = []) :
    CkOK (O ++ frames ps') (L ++ writeRecords Codec.bytes rs') k := by
  obtain ⟨O0, L0, B0, ps, rs, h1, h2, h3, h3', h3'', h4, h5, h6⟩ := h
  refine ⟨O0, L0, B0, ps ++ ps', rs ++ rs', by rw [h1, frames_append, List.append_assoc],
    by rw [h2, writeRecords_append, List.append_assoc], h3, h3', h3'', fun he => ?_, h5, h6⟩
  rw [List.append_eq_nil_iff] at he ⊢
  exact ⟨h4 he.1, hg he.2⟩

theorem CkInv.grow {O L h : Bytes} (H : CkInv O L h) (ps' : List Bytes) (rs' : List (Record Cli.Hash))
    (hg : rs' = [] → ps' = []) : CkInv (O ++ frames ps') (L ++ writeRecords Codec.bytes rs') h :=
  H.imp_right fun ⟨k, h1, h2⟩ => ⟨k, h1, h2.grow ps' rs' hg⟩

theorem writeRecords_ne {rs : List (Record Cli.Hash)} (h : rs ≠ []) : writeRecords Codec.bytes rs ≠ [] := by
  intro he
  have h1 := readRecords_write Codec.bytes rs
  have h0 : readRecords Codec.bytes ([] : Bytes) = (some [], true) := readRecords_write Codec.bytes []
  rw [he, h0] at h1
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h1
  exact h h1.symm

/-! ## Puts on related stores -/

theorem puts_rel {Q : Bytes → Prop} : ∀ (ps : List Bytes) (a b b' : FObjs), ORel Q a.view.objs b.view.objs →
    (∀ p ∈ ps, p ≠ [] ∧ ∀ y, Q y → y ≠ p) → ps.foldlM FObjs.putF b = some b' →
    ∃ a', ps.foldlM FObjs.putF a = some a' ∧ ORel Q a'.view.objs b'.view.objs
  | [], a, b, b', r, _, h => by cases h; exact ⟨a, rfl, r⟩
  | p :: ps, a, b, b', r, hp, h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h ⊢
    have hr := fput_rel r p (hp p (.head _)).1 (hp p (.head _)).2
    unfold FObjs.putF at h ⊢
    cases hb : b.put p with
    | none => rw [hb] at h; cases h
    | some q =>
      rw [hb] at h hr
      cases ha : a.put p with
      | none => rw [ha] at hr; exact (hr : False).elim
      | some q' =>
        rw [ha] at hr
        obtain ⟨_, hr⟩ : q'.1 = q.1 ∧ ORel Q q'.2.view.objs q.2.view.objs := hr
        exact puts_rel ps q'.2 q.2 b' hr (fun x hx => hp x (.tail _ hx)) h

theorem puts_ext : ∀ (ps : List Bytes) (s s' : FObjs), ps.foldlM FObjs.putF s = some s' → FObjs.Ext s s'
  | [], s, s', h => by cases h; exact fun _ _ h => h
  | p :: ps, s, s', h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases h1 : FObjs.putF s p with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      have e2 := puts_ext ps s1 s' h
      unfold FObjs.putF at h1
      cases h2 : s.put p with
      | none => rw [h2] at h1; cases h1
      | some q =>
        rw [h2] at h1; cases h1
        exact fun k x hk => e2 k x (FObjs.get_mono h2 hk)

theorem readCkpt_frame (k : Ckpt) : readCkpt (frame (ckptC.enc k)) = some k := by
  unfold readCkpt
  rw [readFrames_frame]
  exact ckptC.decode_encode k

/-! ## The load -/

theorem loadC_rel {O L : Bytes} {B : FState} (G : FGood O L B) {ck : Bytes} {k : Ckpt}
    (hck : readCkpt ck = some k) (hk : CkOK O L k) (ob : Option Bytes) (hob : ob = none ∨ ob = some O) :
    (loadC ck L ob = .needObjects ∧ ob = none) ∨
      ∃ A pending, loadC ck L ob = .ok A O.length pending ∧ FState.CkRel A B := by
  obtain ⟨O0, L0, B0, ps, rs, hO, hL, hlen, hllen, hlf, hps, G0, hk0⟩ := hk
  obtain ⟨A0, hA0, R0, hA0o⟩ := toState_rel G0 hk0
  have htake : L.take k.logLen = L0 := by rw [hL, hllen, List.take_left']; rfl
  have hpre : ((L.take k.logLen).length == k.logLen &&
      (L.take k.logLen).drop (k.logLen - k.lastFrame.length) == k.lastFrame) = true := by
    rw [htake, hllen]
    obtain ⟨pre, hpre⟩ := hlf
    subst hpre
    simp
  have hsuf : L.drop k.logLen = writeRecords Codec.bytes rs := by
    rw [hL, hllen, List.drop_left]
  rw [loadC_eq]
  unfold loadC0
  rw [hck]
  simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA0, hsuf]
  by_cases hrs : rs = []
  · subst hrs
    have hps' := hps rfl
    subst hps'
    have e1 : O = O0 := by rw [hO]; simp [frames]
    have e2 : L = L0 := by rw [hL]; simp [writeRecords, frames]
    subst e1; subst e2
    have : B0 = B := by
      have h1 := G0.load; rw [G.load] at h1; cases h1; rfl
    subst this
    refine .inr ⟨A0, 0, ?_, R0⟩
    simp only [show writeRecords Codec.bytes ([] : List (Record Cli.Hash)) = [] from rfl, List.isEmpty_nil,
      ↓reduceIte, hlen]
  · have hne : (writeRecords Codec.bytes rs).isEmpty = false := by
      cases h : (writeRecords Codec.bytes rs).isEmpty
      · rfl
      · exact absurd (List.isEmpty_iff.1 h) (writeRecords_ne hrs)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rcases hob with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · right
      -- the full load, split at the checkpoint
      obtain ⟨ps0, rs0, f1, f2, f3, f4⟩ := FState.load_ok G0.load
      obtain ⟨psa, rsa, g1, g2, g3, g4⟩ := FState.load_ok G.load
      have hcl : (readFrames O0).2 = [] := by rw [f1]
      have hfr : readFrames O = (ps0 ++ ps, []) := by
        rw [hO, readFrames_append_clean _ _ hcl, f1, readFrames_frames]
      rw [hfr] at g1
      simp only [Prod.mk.injEq, and_true] at g1
      subst g1
      have hrr : readRecords Codec.bytes L = (some (rs0 ++ rs), true) := by
        rw [hL]; exact readRecords_append_clean _ f3 rs
      rw [hrr] at g3
      simp only [Prod.mk.injEq, Option.some.injEq, and_true] at g3
      subst g3
      rw [List.foldlM_append, f2] at g2
      simp only [bind, Option.bind] at g2
      -- objects past the checkpoint
      have hdrop : O.drop k.objLen = frames ps := by rw [hO, hlen, List.drop_left]
      simp only [hdrop, readFrames_frames, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnd := G.nodup
      rw [hfr] at hnd
      have hdec := G.dec
      rw [hfr] at hdec
      have f2' : ps0.foldlM putF ObjStore.empty = some B0.objs.view := by
        rw [show (ObjStore.empty : ObjStore Cli.Hash) = ({} : FObjs).view from rfl,
          FState.foldlM_putF_view, f2]; rfl
      have hQ : ORel (fun y => y ∈ ps0 ∧ QC (fun c => B0.changes.contains c) y)
          A0.objs.view.objs B0.objs.view.objs := by
        rw [hA0o]
        show ORel _ ((k.hashes.map (·, ByteArray.empty)).map fun p => (p.1, p.2.toList)) _
        rw [List.map_map, hk0.hashes, ← FObjs.view_keys]
        have : (fun p : Cli.Hash × ByteArray => (p.1, p.2.toList)) ∘ (·, ByteArray.empty) =
            fun h : Cli.Hash => (h, ([] : Bytes)) := by
          funext h; simp
        rw [this]
        exact orel_hashes _ _ fun p hp => by
          rcases putF_mem ps0 _ _ f2' p hp with h | h
          · cases h
          · exact ⟨h, G0.dec _ (by rw [f1]; exact h)⟩
      have hpsok : ∀ p ∈ ps, p ≠ [] ∧ ∀ y, (y ∈ ps0 ∧ QC (fun c => B0.changes.contains c) y) → y ≠ p := by
        intro p hp
        refine ⟨fun he => ?_, fun y hy hyp => ?_⟩
        · obtain ⟨o, ho, -⟩ := hdec p (List.mem_append_right _ hp)
          rw [he, cobj_decode_nil] at ho; cases ho
        · subst hyp
          exact (List.nodup_append.1 hnd).2.2 y hy.1 y hp rfl
      obtain ⟨X, hX, hXr⟩ := puts_rel ps A0.objs B0.objs B.objs hQ hpsok g2
      have hX' : ps.foldlM (fun s b => (FObjs.put b s).map (·.2)) A0.objs = some X := hX
      rw [hX']
      simp only [readRecords_write]
      -- replay past the checkpoint
      have hext := puts_ext ps B0.objs B.objs g2
      have h4 := FState.foldlM_replay_ext (Y := B.objs) f4 hext
      rw [List.foldlM_append] at g4
      simp only [bind, Except.bind] at h4 g4
      rw [h4] at g4
      have R1 : FState.CkRel { A0 with objs := X } { B0 with objs := B.objs } :=
        R0.with_objs X B.objs (hXr.imp fun y hy => hy.2)
      obtain ⟨A, hA, RA⟩ := R1.foldlM_replay g4
      rw [hA]
      exact ⟨A, rs.length, rfl, RA⟩

end Mochi.Impl.Fast
