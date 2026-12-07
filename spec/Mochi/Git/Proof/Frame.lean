import Mochi.Git.Proof.Body
import Mochi.Git.Proof.Fields

/-! Codec proofs for the object frame `<type> <size>\0<body>`. -/

namespace Mochi.Git.Proof

theorem ba_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; simp_all

theorem size_eq_length (a : ByteArray) : a.size = a.data.toList.length := by
  rw [Array.length_toList]; rfl

theorem extract_toList (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  simp [List.extract]

theorem ObjType.name_facts (ty : ObjType) :
    0x20 ∉ ty.name ∧ 0 ∉ ty.name ∧ ty.name.length ≤ 6 ∧ ObjType.ofName ty.name = some ty := by
  cases ty <;> decide

theorem ObjType.name_ofName {t : Bytes} {ty : ObjType} (h : ObjType.ofName t = some ty) :
    ty.name = t := by
  unfold ObjType.ofName at h
  split at h
  · cases h; subst_vars; rfl
  · split at h
    · cases h; subst_vars; rfl
    · split at h
      · cases h; subst_vars; rfl
      · split at h
        · cases h; subst_vars; rfl
        · cases h

theorem header_eq (ty : ObjType) (n : Nat) :
    header ty n = ty.name ++ 0x20 :: (decimal n ++ [0]) := by simp [header]

/-- What the decoder computes on a frame. -/
def decodeBody (hl : Nat) (ty : ObjType) (B : Bytes) : Option Obj :=
  match ty with
  | .blob => some (.blob B.toByteArray)
  | .tree => (decodeTree hl B).map .tree
  | .commit => (decodeHeaded B).map .commit
  | .tag => (decodeHeaded B).map .tag

theorem decode_frame {hl : Nat} {b : ByteArray} {ty : ObjType} {B : Bytes}
    (hb : b.data.toList = header ty B.length ++ B) (hB : B.length < 10 ^ 20) :
    Obj.decode hl b = decodeBody hl ty B := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := ObjType.name_facts ty
  have hd := length_decimal hB
  have hd0 : (0 : UInt8) ∉ decimal B.length := fun h => by
    have := mem_decimal h; simp at this
  have htake : (b.extract 0 maxHeader).data.toList =
      ty.name ++ 0x20 :: (decimal B.length ++ 0 :: B.take (maxHeader - (header ty B.length).length)) := by
    rw [extract_toList, hb, List.drop_zero, Nat.sub_zero, List.take_append, List.take_of_length_le]
    · simp [header]
    · simp [header, maxHeader]; omega
  have hk : ty.name.length + (decimal B.length).length + 2 = (header ty B.length).length := by
    simp [header]; omega
  have hsize : b.size = (header ty B.length).length + B.length := by
    rw [size_eq_length, hb, List.length_append]
  have hbody : (b.extract (header ty B.length).length b.size).data.toList = B := by
    rw [extract_toList, hb, List.drop_left, hsize]
    simp
  unfold Obj.decode
  rw [htake, splitOn?_append' hn1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [splitOn?_append' hd0]
  simp only [Option.bind_some, hn4, parseDecimal_decimal, hk]
  have hbody' : b.extract (header ty B.length).length b.size = B.toByteArray :=
    ba_ext (by rw [hbody]; simp)
  have hc : ¬ (b.size ≠ (header ty B.length).length + B.length ∨ 10 ^ 20 ≤ B.length) := by omega
  cases ty <;> simp only [decodeBody, hbody', hbody, List.data_toByteArray, hc, ite_false]

theorem decode_some {hl : Nat} {b : ByteArray} {o : Obj} (h : Obj.decode hl b = some o) :
    ∃ ty B, b.data.toList = header ty B.length ++ B ∧ B.length < 10 ^ 20 ∧
      decodeBody hl ty B = some o := by
  unfold Obj.decode at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : splitOn? 0x20 (b.extract 0 maxHeader).data.toList with
  | none => simp only [h1, Option.bind_none, reduceCtorEq] at h
  | some tr =>
    obtain ⟨t, r⟩ := tr
    simp only [h1, Option.bind_some] at h
    cases h2 : splitOn? 0 r with
    | none => simp only [h2, Option.bind_none, reduceCtorEq] at h
    | some nr =>
      obtain ⟨n, r'⟩ := nr
      simp only [h2, Option.bind_some] at h
      cases h3 : ObjType.ofName t with
      | none => simp only [h3, Option.bind_none, reduceCtorEq] at h
      | some ty =>
        simp only [h3, Option.bind_some] at h
        cases h4 : parseDecimal n with
        | none => simp only [h4, Option.bind_none, reduceCtorEq] at h
        | some size =>
          simp only [h4, Option.bind_some] at h
          by_cases hc : b.size ≠ t.length + n.length + 2 + size ∨ 10 ^ 20 ≤ size
          · simp only [hc, ite_true, Option.bind_none, reduceCtorEq] at h
          · simp only [hc, ite_false, Option.pure_def, Option.bind_some] at h
            have hs : b.size = t.length + n.length + 2 + size := by omega
            have hlt : size < 10 ^ 20 := by omega
            obtain ⟨e1, -⟩ := splitOn?_some h1
            obtain ⟨e2, -⟩ := splitOn?_some h2
            have et := ObjType.name_ofName h3
            have en := decimal_parseDecimal h4
            subst e2
            have hL : b.data.toList = header ty size ++ b.data.toList.drop (t.length + n.length + 2) := by
              have := List.take_append_drop maxHeader b.data.toList
              rw [extract_toList, List.drop_zero, Nat.sub_zero] at e1
              rw [e1] at this
              have hd : b.data.toList.drop (t.length + n.length + 2) = r' ++ b.data.toList.drop maxHeader := by
                conv => lhs; rw [← this]
                have ea : t ++ 32 :: (n ++ 0 :: r') ++ b.data.toList.drop maxHeader =
                    (t ++ 32 :: n ++ [0]) ++ (r' ++ b.data.toList.drop maxHeader) := by simp
                rw [ea, List.drop_left' (by simp; omega)]
              rw [hd, header_eq, et, en]
              conv => lhs; rw [← this]
              simp
            refine ⟨ty, b.data.toList.drop (t.length + n.length + 2), ?_, ?_, ?_⟩
            · have hlen : (b.data.toList.drop (t.length + n.length + 2)).length = size := by
                simp [← size_eq_length, hs]
              rw [hlen]; exact hL
            · simp [← size_eq_length, hs]; exact hlt
            · have hbody : (b.extract (t.length + n.length + 2) b.size).data.toList =
                  b.data.toList.drop (t.length + n.length + 2) := by
                rw [extract_toList, List.take_of_length_le]
                simp [← size_eq_length]
              have hbody' : b.extract (t.length + n.length + 2) b.size =
                  (b.data.toList.drop (t.length + n.length + 2)).toByteArray :=
                ba_ext (by rw [hbody]; simp)
              cases ty <;> simp only [decodeBody, hbody, hbody', List.data_toByteArray] at h ⊢ <;> exact h

end Mochi.Git.Proof
