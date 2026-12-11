module

public import MochiMmap.Fetch
public import MochiMmap.DecodeC

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding

abbrev ByteDecoder := Int64 → List UInt8 → Option (Decoded × List UInt8)

def exactWith (decode : ByteDecoder) (pc : Int64) (bytes : List UInt8) : Option Decoded :=
  match decode pc bytes with
  | some (d, []) => some d
  | _ => none

/-- The incremental fetch algorithm with an explicit instruction decoder. -/
def fetchAuxWith (decode : ByteDecoder) (read : Nat → Option UInt8) (pc : Int64) :
    Nat → List UInt8 → Option Decoded
  | fuel, bytes =>
    match exactWith decode pc bytes with
    | some d => some d
    | none => match fuel with
      | 0 => none
      | n + 1 => match read bytes.length with
        | none => none
        | some b => fetchAuxWith decode read pc n (bytes ++ [b])

def fetchWith (decode : ByteDecoder) (m : DataMem) (pc : Int64) : Option Decoded :=
  fetchAuxWith decode (fun i => m.get? (pc.toBitVec + BitVec.ofNat 64 i)) pc 15 []

/-- Instantiating the explicit decoder recovers the original fetch function. -/
theorem fetchAuxWith_base (read : Nat → Option UInt8) (pc : Int64) (fuel : Nat)
    (bytes : List UInt8) :
    fetchAuxWith decodeOne read pc fuel bytes = fetchAux read pc fuel bytes := by
  induction fuel generalizing bytes with
  | zero =>
    simp only [fetchAuxWith, fetchAux, exactWith, decodeExact]
    cases hd : decodeOne pc bytes with
    | none => rfl
    | some pair =>
      rcases pair with ⟨decoded, tail⟩
      cases tail <;> rfl
  | succ n ih =>
    unfold fetchAuxWith fetchAux
    change (match decodeExact pc bytes with
      | some d => some d
      | none => match read bytes.length with
        | none => none
        | some b => fetchAuxWith decodeOne read pc n (bytes ++ [b])) = _
    cases hd : decodeExact pc bytes with
    | some d => rfl
    | none =>
      cases hr : read bytes.length with
      | none => rfl
      | some b => exact ih (bytes ++ [b])

theorem fetchWith_base (m : DataMem) (pc : Int64) : fetchWith decodeOne m pc = fetch m pc :=
  fetchAuxWith_base _ _ _ _

/-- The same Kraken instruction effects, with an explicit fetch function. -/
def stepWith (lookup : DataMem → Int64 → Option Decoded) (s : MachineState) : Effects :=
  match lookup s.data.dmem s.pc with
  | none => .unimplemented "unsupported instruction bytes"
  | some d => instruction d s

def returnsWith (lookup : DataMem → Int64 → Option Decoded) (stop : Int64)
    (post : MachineState → Prop) : Nat → MachineState → Prop
  | fuel, s => if s.pc = stop then post s else
    match fuel with
    | 0 => False
    | n + 1 => (stepWith lookup s).All (returnsWith lookup stop post n)

theorem stepWith_base (s : MachineState) : stepWith fetch s = step s := rfl

/-- Every original execution statement is the corresponding instance of the
explicit-fetch execution predicate. -/
theorem returnsWith_base (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (s : MachineState) : returnsWith fetch stop post fuel s = returns stop post fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold returnsWith returns
    by_cases hs : s.pc = stop
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte, stepWith_base]
      rw [funext ih]

theorem returnsWith_step {lookup : DataMem → Int64 → Option Decoded}
    {s : MachineState} {stop : Int64} {post : MachineState → Prop} {n : Nat} {d : Decoded}
    (hne : s.pc ≠ stop) (hf : lookup s.data.dmem s.pc = some d)
    (h : (instruction d s).All (returnsWith lookup stop post n)) :
    returnsWith lookup stop post (n + 1) s := by
  simpa only [returnsWith, hne, ↓reduceIte, stepWith, hf] using h

theorem fetchAuxWith_of_bytes (decode : ByteDecoder) {read : Nat → Option UInt8} {code : List UInt8}
    (hread : ∀ i, i < code.length → read i = code[i]?)
    {pc : Int64} {fuel : Nat} {bytes : List UInt8} {d : Decoded}
    (h : fetchAuxWith decode (fun i => code[i]?) pc fuel bytes = some d) :
    fetchAuxWith decode read pc fuel bytes = some d := by
  induction fuel generalizing bytes with
  | zero =>
    cases hd : exactWith decode pc bytes <;> simpa [fetchAuxWith, hd] using h
  | succ n ih =>
    cases hd : exactWith decode pc bytes with
    | some decoded => simpa [fetchAuxWith, hd] using h
    | none =>
      cases hb : code[bytes.length]? with
      | none => simp [fetchAuxWith, hd, hb] at h
      | some b =>
        have hi : bytes.length < code.length := List.getElem?_eq_some_iff.mp hb |>.1
        have hr := (hread bytes.length hi).trans hb
        simp only [fetchAuxWith, hd, hb] at h
        simpa only [fetchAuxWith, hd, hr] using ih h


theorem fetchWith_of_loaded_at (decode : ByteDecoder) {m : DataMem} {base : Int64} {code : List UInt8}
    (hc : BytesAt m base.toBitVec code) (pc : Nat) (hp : pc < code.length)
    {d : Decoded}
    (h : fetchAuxWith decode (fun i => (code.drop pc)[i]?) (base + .ofNat pc) 15 [] = some d) :
    fetchWith decode m (base + .ofNat pc) = some d := by
  apply fetchAuxWith_of_bytes decode (code := code.drop pc) ?_ h
  intro i hi
  have hk : pc + i < code.length := by
    simp only [List.length_drop] at hi
    omega
  have he := hc (pc + i) hk
  change m.get? (base.toBitVec + BitVec.ofNat 64 (pc + i)) = some code[pc + i]! at he
  have ha : (base + Int64.ofNat pc).toBitVec + BitVec.ofNat 64 i =
      base.toBitVec + BitVec.ofNat 64 (pc + i) := by
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  rw [ha, he]
  rw [List.getElem?_drop, List.getElem?_eq_getElem hk, getElem!_pos code (pc + i) hk]

def fetchC (m : DataMem) (pc : Int64) : Option Decoded := fetchWith decodeC m pc


theorem effects_all_mono (e : Effects) : ∀ (P Q : MachineState → Prop),
    (∀ t, P t → Q t) → e.All P → e.All Q := by
  induction e with
  | done t => intro P Q h hp; exact h t hp
  | unimplemented => intro _ _ _ hp; exact hp
  | gp_unaligned => intro _ _ _ hp; exact hp
  | nonmem_load => intro _ _ _ hp; exact hp
  | nonmem_store => intro _ _ _ hp; exact hp
  | undefined cont ih => intro P Q h hp v; exact ih v P Q h (hp v)
  | require_read_access p w cont ih => intro P Q h hp; exact ih () P Q h hp
  | require_write_access p w cont ih => intro P Q h hp; exact ih () P Q h hp
  | require_exec_access p cont ih => intro P Q h hp; exact ih () P Q h hp

/-- A verified finite execution also satisfies every larger instruction bound. -/
theorem returnsWith_fuel_mono {lookup : DataMem → Int64 → Option Decoded}
    {stop : Int64} {post : MachineState → Prop} {n m : Nat} {s : MachineState}
    (hle : n ≤ m) (h : returnsWith lookup stop post n s) :
    returnsWith lookup stop post m s := by
  induction n generalizing m s with
  | zero =>
    by_cases hs : s.pc = stop
    · rw [returnsWith.eq_def]
      dsimp only
      rw [ite_eq_left hs]
      simpa only [returnsWith, hs, ↓reduceIte] using h
    · simpa only [returnsWith, hs, ↓reduceIte] using h
  | succ n ih =>
    by_cases hs : s.pc = stop
    · rw [returnsWith.eq_def]
      dsimp only
      rw [ite_eq_left hs]
      simpa only [returnsWith, hs, ↓reduceIte] using h
    · cases m with
      | zero => omega
      | succ m =>
        rw [returnsWith.eq_def] at h ⊢
        dsimp only at h ⊢
        rw [ite_eq_right hs] at h ⊢
        exact effects_all_mono _ _ _ (fun t ht => ih (by omega) ht) h

/-- Transporting a final-state predicate preserves the same execution bound. -/
theorem returnsWith_post_mono {lookup : DataMem → Int64 → Option Decoded}
    {stop : Int64} {P Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hpost : ∀ t, P t → Q t) (h : returnsWith lookup stop P n s) :
    returnsWith lookup stop Q n s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s.pc = stop
    · simpa only [returnsWith, hs, ↓reduceIte] using hpost s (by
        simpa only [returnsWith, hs, ↓reduceIte] using h)
    · simpa only [returnsWith, hs, ↓reduceIte] using h
  | succ n ih =>
    by_cases hs : s.pc = stop
    · simpa only [returnsWith, hs, ↓reduceIte] using hpost s (by
        simpa only [returnsWith, hs, ↓reduceIte] using h)
    · rw [returnsWith.eq_def] at h ⊢
      dsimp only at h ⊢
      rw [ite_eq_right hs] at h ⊢
      exact effects_all_mono _ _ _ (fun t ht => ih ht) h

end Mochi.Machine.Mmap
