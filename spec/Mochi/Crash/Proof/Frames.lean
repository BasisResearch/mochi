import Mochi.Crash.Wal

/-!
# Frames, and the per-file halves of `Allowed`

* `readLog_take`: reading whole frames followed by any prefix of more frames
  gives the whole frames and a prefix of the others.
* The ghost state: each issued batch carries whether it was acknowledged and
  whether its objects are durable (`GB`). `OOK` is what the objects file may
  hold, `ROK` what the log may hold; together they give `Allowed`
  (`allowed_of`).
-/

namespace Mochi.Crash.Proof

open Mochi.Crash
open Mochi.Impl (frames frame readLog readFrames readLog_append readLog_frames readLog_torn)

theorem frames_cons (p : Bytes) (ps : List Bytes) : frames (p :: ps) = frame p ++ frames ps := by
  simp [frames, List.flatMap_cons]

theorem frames_append (ps qs : List Bytes) : frames (ps ++ qs) = frames ps ++ frames qs := by
  simp [frames, List.flatMap_append]

theorem readLog_take (ps qs : List Bytes) (m : Nat) :
    ∃ q, q ≤ qs.length ∧ readLog (frames ps ++ (frames qs).take m) = ps ++ qs.take q ∧
      ((frames qs).length ≤ m → q = qs.length) := by
  induction qs generalizing ps m with
  | nil =>
    refine ⟨0, Nat.le_refl _, ?_, fun _ => rfl⟩
    simpa [frames] using readLog_frames ps
  | cons p qs ih =>
    rw [frames_cons]
    by_cases hm : m < (frame p).length
    · refine ⟨0, Nat.zero_le _, ?_, fun h => ?_⟩
      · rw [List.take_append_of_le_length (Nat.le_of_lt hm), readLog_torn ps p hm]; simp
      · simp at h; omega
    · obtain ⟨q, hq, he, hlen⟩ := ih (ps ++ [p]) (m - (frame p).length)
      refine ⟨q + 1, Nat.succ_le_succ hq, ?_, fun h => ?_⟩
      · have e1 : (frame p ++ frames qs).take m = frame p ++ (frames qs).take (m - (frame p).length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        have e2 : frames ps ++ frame p = frames (ps ++ [p]) := by simp [frames]
        rw [e1, ← List.append_assoc, e2, he]; simp
      · simp at h
        have := hlen (by omega)
        simp [this]

theorem readLog_valid (c : Bytes) : readLog (valid c) = readLog c := by
  unfold valid; exact readLog_frames _

/-! ## The ghost state -/

/-- An issued batch, whether it was acknowledged, whether its objects are durable. -/
abbrev GB := List (Batch × Bool × Bool)

def proj (G : GB) : List (Batch × Bool) := G.map fun x => (x.1, x.2.1)

/-- What the objects file may hold: a prefix of each batch's objects, whole if
the batch is acknowledged or its objects are durable. -/
inductive OOK : GB → List Bytes → Prop
  | nil : OOK [] []
  | snoc {G os} {b : Batch} {a d : Bool} {q : Nat} :
      OOK G os → q ≤ b.objs.length → (a = true ∨ d = true → q = b.objs.length) →
      OOK (G ++ [(b, a, d)]) (os ++ b.objs.take q)

/-- What the log may hold: a prefix of each batch's records, whole if the
batch is acknowledged, and empty unless its objects are durable. -/
inductive ROK : GB → List Bytes → Prop
  | nil : ROK [] []
  | snoc {G rs} {b : Batch} {a d : Bool} {p : Nat} :
      ROK G rs → p ≤ b.recs.length → (a = true → p = b.recs.length) → (0 < p → d = true) →
      ROK (G ++ [(b, a, d)]) (rs ++ b.recs.take p)

theorem snoc_inj {α} {l l' : List α} {x x' : α} (h : l ++ [x] = l' ++ [x']) : l = l' ∧ x = x' := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem OOK.inv {G : GB} {x : Batch × Bool × Bool} {os : List Bytes} (h : OOK (G ++ [x]) os) :
    ∃ os₀ q, OOK G os₀ ∧ q ≤ x.1.objs.length ∧ (x.2.1 = true ∨ x.2.2 = true → q = x.1.objs.length) ∧
      os = os₀ ++ x.1.objs.take q := by
  generalize hG : G ++ [x] = L at h
  cases h with
  | nil => simp at hG
  | snoc h hq hf =>
    obtain ⟨rfl, rfl⟩ := snoc_inj hG
    exact ⟨_, _, h, hq, hf, rfl⟩

theorem ROK.inv {G : GB} {x : Batch × Bool × Bool} {rs : List Bytes} (h : ROK (G ++ [x]) rs) :
    ∃ rs₀ p, ROK G rs₀ ∧ p ≤ x.1.recs.length ∧ (x.2.1 = true → p = x.1.recs.length) ∧
      (0 < p → x.2.2 = true) ∧ rs = rs₀ ++ x.1.recs.take p := by
  generalize hG : G ++ [x] = L at h
  cases h with
  | nil => simp at hG
  | snoc h hp ha hd =>
    obtain ⟨rfl, rfl⟩ := snoc_inj hG
    exact ⟨_, _, h, hp, ha, hd, rfl⟩

theorem OOK.nil_inv {os : List Bytes} (h : OOK [] os) : os = [] := by
  generalize hG : ([] : GB) = L at h
  cases h with
  | nil => rfl
  | snoc => simp at hG

theorem ROK.nil_inv {rs : List Bytes} (h : ROK [] rs) : rs = [] := by
  generalize hG : ([] : GB) = L at h
  cases h with
  | nil => rfl
  | snoc => simp at hG

theorem allowed_of_aux : ∀ (n : Nat) {G : GB} {os rs : List Bytes}, G.length = n →
    OOK G os → ROK G rs → Allowed (proj G) os rs := by
  intro n
  induction n with
  | zero =>
    intro G os rs hn ho hr
    have : G = [] := List.eq_nil_of_length_eq_zero hn
    subst this
    rw [ho.nil_inv, hr.nil_inv]; exact .nil
  | succ n ih =>
    intro G os rs hn ho hr
    rcases List.eq_nil_or_concat G with rfl | ⟨G, x, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at hn ho hr ⊢
    have hn' : G.length = n := by simp at hn; omega
    obtain ⟨os₀, q, ho₀, hq, hqf, rfl⟩ := ho.inv
    obtain ⟨rs₀, p, hr₀, hp, hpf, hpd, rfl⟩ := hr.inv
    obtain ⟨b, a, d⟩ := x
    simp only [proj, List.map_append, List.map_cons, List.map_nil]
    refine .snoc (ih hn' ho₀ hr₀) hq hp (fun ha => ⟨hqf (Or.inl ha), hpf ha⟩) (fun hp0 => hqf (Or.inr (hpd hp0)))

/-! ## Issued batches -/

theorem allowed_of {G : GB} {os rs : List Bytes} (ho : OOK G os) (hr : ROK G rs) :
    Allowed (proj G) os rs := allowed_of_aux _ rfl ho hr

theorem issued_snoc (h : List Obs) (o : Obs) :
    issued (h ++ [o]) = match o with
      | .begin b => issued h ++ [(b, false)]
      | .ack => markLast (issued h)
      | .recovered .. => issued h := by
  cases o <;> simp [issued, List.foldl_append]

theorem markLast_snoc : ∀ (L : List (Batch × Bool)) (x : Batch × Bool),
    markLast (L ++ [x]) = L ++ [(x.1, true)]
  | [], _ => rfl
  | [y], x => rfl
  | y :: z :: L, x => by
    show y :: markLast (z :: L ++ [x]) = _
    rw [show z :: L ++ [x] = (z :: L) ++ [x] from rfl, markLast_snoc (z :: L) x]; rfl

theorem markLast_nil : markLast [] = [] := rfl

/-- Acknowledge the last batch in the ghost state. -/
def ackLast : GB → GB
  | [] => []
  | [(b, _, d)] => [(b, true, d)]
  | x :: l => x :: ackLast l

theorem ackLast_snoc : ∀ (G : GB) (x : Batch × Bool × Bool),
    ackLast (G ++ [x]) = G ++ [(x.1, true, x.2.2)]
  | [], _ => rfl
  | [y], x => rfl
  | y :: z :: L, x => by
    show y :: ackLast (z :: L ++ [x]) = _
    rw [show z :: L ++ [x] = (z :: L) ++ [x] from rfl, ackLast_snoc (z :: L) x]; rfl

end Mochi.Crash.Proof
