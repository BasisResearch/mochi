import Mochi.Impl.Cli

/-!
# Helpers for `CliIO`: loading after an append

Frames read off a file with no torn tail are still read off when more bytes
are appended (`readFrames_append_clean`), and replaying the log over a larger
object store gives the same state (`foldlM_replay_ext`). Together these say
that appending one object frame and its log records extends `load`'s two folds.
-/

namespace Mochi.Impl.Cli

open Mochi.Impl Mochi.Impl.Codec

theorem decNat_append : ∀ {b r t : Bytes} {n : Nat}, decNat b = some (n, r) →
    decNat (b ++ t) = some (n, r ++ t)
  | [], _, _, _, h => by cases h
  | x :: b, r, t, n, h => by
    unfold decNat at h ⊢
    simp only [List.cons_append]
    split
    · next hx => rw [if_pos hx] at h; cases h; rfl
    · next hx =>
      rw [if_neg hx] at h
      obtain ⟨⟨m, r'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      rw [decNat_append h']
      rfl

theorem unframe_append {b p r t : Bytes} (h : unframe b = some (p, r)) :
    unframe (b ++ t) = some (p, r ++ t) := by
  unfold unframe at h ⊢
  cases hd : decNat b with
  | none => simp [hd] at h
  | some nr =>
    obtain ⟨n, r'⟩ := nr
    rw [hd] at h
    simp only at h
    rw [decNat_append hd]
    simp only
    split at h
    · next hc =>
      cases h
      obtain ⟨h1, h2⟩ := hc
      have e1 : (r' ++ t).take n = r'.take n := List.take_append_of_le_length (by omega)
      have e2 : (r' ++ t).drop n = r'.drop n ++ t := List.drop_append_of_le_length (by omega)
      have e3 : (r'.drop n ++ t).take 8 = (r'.drop n).take 8 :=
        List.take_append_of_le_length (by simp; omega)
      have e4 : (r' ++ t).drop (n + 8) = r'.drop (n + 8) ++ t :=
        List.drop_append_of_le_length (by omega)
      rw [if_pos ⟨by simp; omega, by rw [e2, e3, e1]; exact h2⟩, e1, e4]
    · cases h

theorem readFrames_some {b p r : Bytes} (h : unframe b = some (p, r)) :
    readFrames b = (p :: (readFrames r).1, (readFrames r).2) := by
  rw [readFrames]
  split
  · next q r' h' => rw [h] at h'; cases h'; rfl
  · next h' => rw [h] at h'; cases h'

theorem readFrames_append_clean : ∀ (b t : Bytes), (readFrames b).2 = [] →
    readFrames (b ++ t) = ((readFrames b).1 ++ (readFrames t).1, (readFrames t).2) := by
  intro b
  induction hn : b.length using Nat.strongRecOn generalizing b with
  | ind n ih =>
    intro t hb
    cases hu : unframe b with
    | none =>
      rw [readFrames_none hu] at hb ⊢
      cases hb
      rfl
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have hl := unframe_length hu
      rw [readFrames_some hu] at hb ⊢
      rw [readFrames_some (unframe_append hu), ih r.length (hn ▸ hl) r rfl t hb]
      rfl

theorem readFrames_frames (ps : List Bytes) : readFrames (frames ps) = (ps, []) := by
  have := readFrames_append ps []
  rw [List.append_nil, readFrames_nil] at this
  rw [this, List.append_nil]

theorem readRecords_append_clean {H} (ch : Codec H) {b : Bytes} {rs : List (Record H)}
    (h : readRecords ch b = (some rs, true)) (rs' : List (Record H)) :
    readRecords ch (b ++ writeRecords ch rs') = (some (rs ++ rs'), true) := by
  unfold readRecords at h ⊢
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ht : (readFrames b).2 = [] := List.isEmpty_iff.1 h2
  unfold writeRecords
  rw [readFrames_append_clean _ _ ht, readFrames_frames]
  simp only [List.mapM_append, h1, mapM_decode]
  rfl

/-! ## Replay over a larger object store -/

def Ext (X Y : ObjStore Hash) : Prop := ∀ k x, X.get k = some x → Y.get k = some x

theorem replay_objs {s t : State} {r : Record Hash} (h : replay s r = .ok t) : t.objs = s.objs := by
  unfold replay at h
  cases r with
  | submit k =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | land c =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; rfl
    · cases h

theorem foldlM_replay_objs : ∀ {rs : List (Record Hash)} {s t : State},
    rs.foldlM replay s = .ok t → t.objs = s.objs
  | [], s, t, h => by cases h; rfl
  | r :: rs, s, t, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next s' hs => rw [foldlM_replay_objs h, replay_objs hs]

theorem replay_ext {s t : State} {r : Record Hash} {Y : ObjStore Hash} (h : replay s r = .ok t)
    (he : Ext s.objs Y) : replay { s with objs := Y } r = .ok { t with objs := Y } := by
  unfold replay at h ⊢
  cases r with
  | submit k =>
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · next o ho =>
      have ho' : ObjStore.getObj changeObjC Y k = some o := by
        unfold ObjStore.getObj at ho ⊢
        cases hg : s.objs.get k with
        | none => rw [hg] at ho; cases ho
        | some x => rw [hg] at ho; rw [he k x hg]; exact ho
      rw [ho']
      simp only
      split at h
      · next st hst => cases h; first | rfl | simp [hst]
      · cases h
    · cases h
  | land c =>
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · next st hst => cases h; first | rfl | simp [hst]
    · cases h

theorem foldlM_replay_ext : ∀ {rs : List (Record Hash)} {s t : State} {Y : ObjStore Hash},
    rs.foldlM replay s = .ok t → Ext s.objs Y →
      rs.foldlM replay { s with objs := Y } = .ok { t with objs := Y }
  | [], s, t, Y, h, _ => by cases h; rfl
  | r :: rs, s, t, Y, h, he => by
    simp only [List.foldlM_cons, bind, Except.bind] at h ⊢
    split at h
    · cases h
    · next s' hs =>
      rw [replay_ext hs he]
      simp only
      exact foldlM_replay_ext h (replay_objs hs ▸ he)

/-! ## `load`, unfolded -/

def putF (s : ObjStore Hash) (b : Bytes) : Option (ObjStore Hash) :=
  (ObjStore.put objHash b s).map (·.2)

theorem load_ok {b1 b2 : Bytes} {st : State} (h : load b1 b2 = .ok st) :
    ∃ ps rs, readFrames b1 = (ps, []) ∧ ps.foldlM putF ObjStore.empty = some st.objs ∧
      readRecords Codec.bytes b2 = (some rs, true) ∧
      rs.foldlM replay { State.empty with objs := st.objs } = .ok st := by
  unfold load at h
  rcases hf : readFrames b1 with ⟨ps, t⟩
  rcases hr : readRecords Codec.bytes b2 with ⟨ors, ok⟩
  rw [hf, hr] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases t with
  | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | nil =>
    cases ho : ps.foldlM putF ObjStore.empty with
    | none =>
      have : ps.foldlM (fun s b => Option.map (fun x => x.snd) (ObjStore.put objHash b s))
        ObjStore.empty = none := ho
      simp [this, throw, throwThe, MonadExceptOf.throw] at h
    | some os =>
      have : ps.foldlM (fun s b => Option.map (fun x => x.snd) (ObjStore.put objHash b s))
        ObjStore.empty = some os := ho
      simp only [this, List.isEmpty_nil, if_true] at h
      cases ok with
      | false => simp [throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        cases ors with
        | none => simp [throw, throwThe, MonadExceptOf.throw] at h
        | some rs =>
          simp only [if_true] at h
          have hobj := foldlM_replay_objs h
          simp only at hobj
          subst hobj
          exact ⟨ps, rs, rfl, ho, rfl, h⟩

theorem load_of {b1 b2 : Bytes} {ps : List Bytes} {rs : List (Record Hash)} {os : ObjStore Hash}
    {st : State} (h1 : readFrames b1 = (ps, [])) (h2 : ps.foldlM putF ObjStore.empty = some os)
    (h3 : readRecords Codec.bytes b2 = (some rs, true))
    (h4 : rs.foldlM replay { State.empty with objs := os } = .ok st) : load b1 b2 = .ok st := by
  unfold load
  have : ps.foldlM (fun s b => Option.map (fun x => x.snd) (ObjStore.put objHash b s))
    ObjStore.empty = some os := h2
  rw [h1, h3]
  simp only [bind, Except.bind, pure, Except.pure, List.isEmpty_nil, if_true, this]
  exact h4

theorem readFrames_frame (p : Bytes) : readFrames (frame p) = ([p], []) := by
  have := readFrames_frames [p]
  simp only [frames, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  exact this

/-- Appending one object frame and some log records to loadable files. -/
theorem load_extend {b1 b2 p : Bytes} {st st' : State} {h : Hash} {objs : ObjStore Hash}
    {recs : List (Record Hash)} (hl : load b1 b2 = .ok st)
    (hp : ObjStore.put objHash p st.objs = some (h, objs))
    (hr : recs.foldlM replay { st with objs := objs } = .ok st') :
    load (b1 ++ frame p) (b2 ++ writeRecords Codec.bytes recs) = .ok st' := by
  obtain ⟨ps, rs, h1, h2, h3, h4⟩ := load_ok hl
  refine load_of (ps := ps ++ [p]) (rs := rs ++ recs) (os := objs) ?_ ?_
    (readRecords_append_clean _ h3 recs) ?_
  · rw [readFrames_append_clean _ _ (by rw [h1]), h1, readFrames_frame]
  · rw [List.foldlM_append, h2]
    simp [putF, hp, bind, Option.bind]
  · rw [List.foldlM_append]
    have he : Ext st.objs objs := fun k x hg => ObjStore.get_mono objHash hp hg
    have := foldlM_replay_ext (Y := objs) h4 he
    simp only [bind, Except.bind] at this ⊢
    rw [this]
    exact hr

/-- Appending log records to loadable files. -/
theorem load_extend_log {b1 b2 : Bytes} {st st' : State} {recs : List (Record Hash)}
    (hl : load b1 b2 = .ok st) (hr : recs.foldlM replay st = .ok st') :
    load b1 (b2 ++ writeRecords Codec.bytes recs) = .ok st' := by
  obtain ⟨ps, rs, h1, h2, h3, h4⟩ := load_ok hl
  refine load_of h1 h2 (readRecords_append_clean _ h3 recs) ?_
  rw [List.foldlM_append]
  simp only [bind, Except.bind] at h4 ⊢
  rw [h4]
  exact hr

/-- `load` reads the files only through `readFrames`. -/
theorem load_congr {b1 b2 c1 c2 : Bytes} (h1 : readFrames b1 = readFrames c1)
    (h2 : readFrames b2 = readFrames c2) : load b1 b2 = load c1 c2 := by
  unfold load readRecords
  rw [h1, h2]

end Mochi.Impl.Cli
