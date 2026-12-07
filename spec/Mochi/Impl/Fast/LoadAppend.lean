import Mochi.Impl.Fast.Cli
import Mochi.Impl.Proof.CliIO

/-!
# Loading a store with a batch appended (C18 daemon)

`load_append`: if the store `o`/`l` loads to `st`, the store with a batch's
frames appended (objects `xs`, records `ys`) loads to `st.extend xs ys`: the
new objects put into `st`'s object store, and the new records replayed on
`st`. Nothing before the batch is replayed again.

This is what makes `mochid`'s in-memory state a cache of the durable log:
the daemon starts from `FState.load` of what recovery reported and, after each
acknowledged batch, extends its state with that batch, so its state is always
`FState.load` of the bytes on disk (`Remote/Daemon.lean`, `cache_inv`).

The proof rests on `submit`, `land` and `replay` never changing the object
store, and reading it only by lookups (`replay_withObjs`): a replay that
succeeded with fewer objects succeeds the same way with more, since putting an
object never changes what an existing hash maps to (`get_put_mono`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Cli

/-! ## Statement -/

/-- The state after appending objects `xs` and records `ys` (frame payloads). -/
def FState.extend (st : FState) (xs ys : List Bytes) : Except String FState := do
  let some os := xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs
    | throw "hash collision in .mochi/objects"
  let some rs := ys.mapM (Record.codec Codec.bytes).decode | throw "undecodable record in .mochi/log"
  rs.foldlM FState.replay { st with objs := os }

/-! ## The object store only grows -/

/-- Putting objects never changes what an existing hash maps to. -/
theorem get_put_mono {b : Bytes} {s s' : FObjs} {h' : Cli.Hash}
    (hp : FObjs.put b s = some (h', s')) : ∀ h v, s.get h = some v → s'.get h = some v :=
  fun _ _ hv => FObjs.get_mono hp hv

theorem foldPut_mono : ∀ (xs : List Bytes) {s s' : FObjs},
    xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) s = some s' →
    ∀ h v, s.get h = some v → s'.get h = some v
  | [], s, s', hf => by cases hf; exact fun _ _ hv => hv
  | x :: xs, s, s', hf => by
    simp only [List.foldlM_cons] at hf
    cases hp : FObjs.put x s with
    | none => rw [hp] at hf; cases hf
    | some p =>
      obtain ⟨h1, s1⟩ := p
      rw [hp] at hf
      exact fun h v hv => foldPut_mono xs hf h v (get_put_mono hp h v hv)

/-! ## Replay does not touch the object store -/

theorem submit_withObjs (o : CObj) (st : FState) (os : FObjs) :
    FState.submit o { st with objs := os } = (FState.submit o st).map ({ · with objs := os }) := by
  unfold FState.submit
  split <;> rfl

theorem submit_objs {o : CObj} {st s : FState} (h : FState.submit o st = some s) : s.objs = st.objs := by
  unfold FState.submit at h
  split at h
  · cases h
  · cases h; rfl

theorem mergeSnaps_withObjs (st : FState) (os : FObjs) (p : Path) :
    ∀ ds, FState.mergeSnaps { st with objs := os } p ds = FState.mergeSnaps st p ds
  | [] => rfl
  | [_] => rfl
  | d :: d' :: ds => by
    simp only [FState.mergeSnaps]
    rw [mergeSnaps_withObjs st os p (d' :: ds)]
    rfl

theorem landMap_withObjs (st : FState) (os : FObjs) :
    FState.landMap { st with objs := os } = FState.landMap st := by
  funext i deps
  unfold FState.landMap
  split
  · rfl
  · simp only [mergeSnaps_withObjs]; rfl

theorem landHead_withObjs (st : FState) (os : FObjs) :
    FState.landHead { st with objs := os } = FState.landHead st := rfl

theorem land_withObjs (i : ChangeId) (st : FState) (os : FObjs) :
    FState.land i { st with objs := os } = (FState.land i st).map ({ · with objs := os }) := by
  unfold FState.land
  show (do let o ← st.changes[i]?; _) = _
  cases st.changes[i]? with
  | none => rfl
  | some o =>
    show (if st.mainSet.contains i = true then none else _) = Option.map _ (if st.mainSet.contains i = true then none else _)
    split
    · rfl
    · show (if _ then none else _) = Option.map _ (if _ then none else _)
      split
      · rfl
      · simp only [landMap_withObjs, landHead_withObjs]; rfl

theorem land_objs {i : ChangeId} {st s : FState} (h : FState.land i st = some s) : s.objs = st.objs := by
  unfold FState.land at h
  revert h
  cases st.changes[i]? with
  | none => intro h; cases h
  | some o =>
    show (if _ then none else _) = _ → _
    split
    · intro h; cases h
    · show (if _ then none else _) = _ → _
      split
      · intro h; cases h
      · intro h; cases h; rfl

theorem getObj_mono {os os' : FObjs} (hm : ∀ h v, os.get h = some v → os'.get h = some v)
    {h : Cli.Hash} {o : CObj} (hg : FObjs.getObj cobjC os h = some o) : FObjs.getObj cobjC os' h = some o := by
  unfold FObjs.getObj at hg ⊢
  cases hv : os.get h with
  | none => rw [hv] at hg; cases hg
  | some v => rw [hv] at hg; rw [hm h v hv]; exact hg

theorem replay_withObjs {st s : FState} {r : Record Cli.Hash} (h : FState.replay st r = .ok s)
    {os : FObjs} (hm : ∀ h v, st.objs.get h = some v → os.get h = some v) :
    FState.replay { st with objs := os } r = .ok { s with objs := os } ∧ s.objs = st.objs := by
  cases r with
  | submit hh =>
    unfold FState.replay at h ⊢
    cases hg : FObjs.getObj cobjC st.objs hh with
    | none => simp [hg] at h
    | some o =>
      have hg' := getObj_mono hm hg
      simp only [hg] at h
      simp only [hg']
      cases hs : FState.submit o st with
      | none => simp [hs] at h
      | some s1 =>
        simp only [hs] at h
        cases h
        rw [submit_withObjs, hs]
        exact ⟨rfl, show s1.objs = st.objs from submit_objs hs⟩
  | land c =>
    simp only [FState.replay] at h ⊢
    cases hl : FState.land c st with
    | none => simp [hl] at h
    | some s1 =>
      simp only [hl] at h
      cases h
      rw [land_withObjs, hl]
      exact ⟨rfl, show s1.objs = st.objs from land_objs hl⟩

theorem replays_withObjs : ∀ (rs : List (Record Cli.Hash)) {st s : FState},
    rs.foldlM FState.replay st = .ok s →
    ∀ {os : FObjs}, (∀ h v, st.objs.get h = some v → os.get h = some v) →
    rs.foldlM FState.replay { st with objs := os } = .ok { s with objs := os } ∧ s.objs = st.objs
  | [], st, s, h, os, hm => by cases h; exact ⟨rfl, rfl⟩
  | r :: rs, st, s, h, os, hm => by
    simp only [List.foldlM_cons] at h ⊢
    cases h1 : FState.replay st r with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨e1, o1⟩ := replay_withObjs h1 hm
      rw [e1]
      have hm1 : ∀ h v, s1.objs.get h = some v → os.get h = some v := by rw [o1]; exact hm
      obtain ⟨e2, o2⟩ := replays_withObjs rs h (os := os) hm1
      refine ⟨?_, o2.trans o1⟩
      have : ({ s1 with objs := os } : FState) = { ({ s1 with objs := os } : FState) with objs := os } := rfl
      exact e2

/-! ## The theorem -/

def putAll (xs : List Bytes) (s : FObjs) : Option FObjs :=
  xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) s

/-- What a successful load consists of. -/
theorem load_ok {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    ∃ os rs, (readFrames o).2 = [] ∧ putAll (readFrames o).1 {} = some os ∧
      readRecords Codec.bytes l = (some rs, true) ∧
      rs.foldlM FState.replay { (default : FState) with objs := os } = .ok st := by
  unfold FState.load at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases hr : readFrames o with
  | mk po to =>
  rw [hr] at h
  simp only at h
  split at h
  · rename_i ht
    split at h
    · rename_i os hp
      cases hl : readRecords Codec.bytes l with
      | mk rs ok =>
      rw [hl] at h
      simp only at h
      split at h
      · rename_i hk
        split at h
        · next _ rs0 =>
          exact ⟨os, rs0, by simpa using ht, hp, by simp_all, h⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem readRecords_append_frames {l : Bytes} {rs : List (Record Cli.Hash)}
    (h : readRecords Codec.bytes l = (some rs, true)) (ys : List Bytes) :
    readRecords Codec.bytes (l ++ frames ys) =
      ((ys.mapM (Record.codec Codec.bytes).decode).map (rs ++ ·), true) := by
  unfold readRecords at h ⊢
  cases hl : readFrames l with
  | mk pl tl =>
  rw [hl] at h
  simp only [Prod.mk.injEq, List.isEmpty_iff] at h
  obtain ⟨h1, rfl⟩ := h
  have := readFrames_append_clean l (frames ys) (by rw [hl])
  rw [this, readFrames_frames, hl]
  simp only [List.isEmpty_nil, Prod.mk.injEq, and_true]
  rw [List.mapM_append, h1]
  cases ys.mapM (Record.codec Codec.bytes).decode <;> rfl

theorem load_append {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (xs ys : List Bytes) :
    FState.load (o ++ frames xs) (l ++ frames ys) = st.extend xs ys := by
  obtain ⟨os, rs, hto, hp, hrl, hf⟩ := load_ok h
  have ⟨_, hso⟩ := replays_withObjs rs hf (os := os) (fun _ _ h => h)
  have hro : readFrames (o ++ frames xs) = ((readFrames o).1 ++ xs, []) := by
    rw [readFrames_append_clean o _ hto, readFrames_frames]
  have hrr := readRecords_append_frames hrl ys
  unfold FState.extend
  rw [hso]
  have hpa : putAll ((readFrames o).1 ++ xs) {} = putAll xs os := by
    unfold putAll at hp ⊢
    rw [List.foldlM_append, hp]; rfl
  unfold FState.load
  rw [hro, hrr]
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, List.isEmpty_nil, ite_true]
  unfold putAll at hpa
  rw [hpa]
  cases hx : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) os with
  | none => rfl
  | some os' =>
    simp only
    cases ys.mapM (Record.codec Codec.bytes).decode with
    | none => rfl
    | some rs' =>
      simp only [Option.map_some]
      rw [List.foldlM_append]
      have hm := foldPut_mono xs hx
      obtain ⟨e, _⟩ := replays_withObjs rs hf (os := os') hm
      simp only at e
      rw [e]
      rfl

end Mochi.Impl.Fast
