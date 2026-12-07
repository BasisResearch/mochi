import Mochi.Git.Object
import Mochi.Git.Proof.Frame

/-!
# The git object codec round-trips

Both directions, for every layer:

* `decode_encode`: a well-formed object decodes from its encoding;
* `encode_decode`: whatever decodes re-encodes to the same bytes. So the
  decoder accepts exactly the encoder's image, and a decoded object has the
  hash of the bytes it came from.

Evidence: `tools/git_codec_check.py` (objects made by git, through both
directions, and real objects hashed by `git hash-object`).
-/

namespace Mochi.Git

theorem parseDecimal_decimal (n : Nat) : parseDecimal (decimal n) = some n :=
  Proof.parseDecimal_decimal n

theorem decimal_parseDecimal {b : Bytes} {n : Nat} (h : parseDecimal b = some n) : decimal n = b :=
  Proof.decimal_parseDecimal h

theorem decodeTree_encodeTree {hl : Nat} {es : List Entry} (h : ∀ e ∈ es, e.WF hl) :
    decodeTree hl (encodeTree es) = some es :=
  Proof.decodeTree_encodeTree h

theorem encodeTree_decodeTree {hl : Nat} {b : Bytes} {es : List Entry}
    (h : decodeTree hl b = some es) : encodeTree es = b :=
  (Proof.encodeTree_decodeTree h).1

theorem decodeHeaded_encode {c : Headed} (h : c.WF) : decodeHeaded c.encode = some c :=
  Proof.decodeHeaded_encode h

theorem encode_decodeHeaded {b : Bytes} {c : Headed} (h : decodeHeaded b = some c) : c.encode = b :=
  (Proof.encode_decodeHeaded h).1

theorem linesFields_fieldsLines {fs : List Field} (h : ∀ f ∈ fs, f.WF) :
    linesFields (fieldsLines fs) = some fs :=
  Proof.linesFields_fieldsLines h

theorem fieldsLines_linesFields {ls : List Bytes} {fs : List Field} (h : linesFields ls = some fs) :
    fieldsLines fs = ls :=
  Proof.fieldsLines_linesFields h

theorem unhex_hex (h : Bytes) : unhex (hex h) = some h :=
  Proof.unhex_hex h

theorem hex_unhex {b h : Bytes} (e : unhex b = some h) : hex h = b :=
  Proof.hex_unhex e

open Proof in
theorem encode_toList (o : Obj) : o.encode.data.toList = header o.type o.body.length ++ o.body := by
  cases o with
  | blob d =>
    simp only [Obj.encode, Obj.type, Obj.body, ByteArray.toList_data_append, List.data_toByteArray,
      size_eq_length]
  | tree es => simp [Obj.encode, Obj.type, Obj.body]
  | commit c => simp [Obj.encode, Obj.type, Obj.body]
  | tag t => simp [Obj.encode, Obj.type, Obj.body]

open Proof in
theorem decode_encode {hl : Nat} {o : Obj} (h : o.WF hl) : Obj.decode hl o.encode = some o := by
  obtain ⟨hlen, hwf⟩ := h
  rw [decode_frame (encode_toList o) hlen]
  cases o with
  | blob d => simp only [decodeBody, Obj.type, Obj.body]; congr 2; exact ba_ext (by simp)
  | tree es => simp [decodeBody, Obj.type, Obj.body, Proof.decodeTree_encodeTree hwf]
  | commit c => simp [decodeBody, Obj.type, Obj.body, Proof.decodeHeaded_encode hwf]
  | tag t => simp [decodeBody, Obj.type, Obj.body, Proof.decodeHeaded_encode hwf]

open Proof in
/-- Both facts at once: the decoded object re-encodes to `b` and is well formed. -/
theorem decode_sound {hl : Nat} {b : ByteArray} {o : Obj} (h : Obj.decode hl b = some o) :
    o.encode = b ∧ Obj.WF hl o := by
  obtain ⟨ty, B, hb, hB, hd⟩ := decode_some h
  cases ty with
  | blob =>
    simp only [decodeBody, Option.some.injEq] at hd; subst hd
    refine ⟨ba_ext ?_, by simpa [Obj.WF, Obj.body] using hB⟩
    rw [encode_toList, hb]; simp [Obj.type, Obj.body]
  | tree =>
    cases e : decodeTree hl B with
    | none => simp [decodeBody, e] at hd
    | some es =>
      simp only [decodeBody, e, Option.map_some, Option.some.injEq] at hd; subst hd
      obtain ⟨h1, h2⟩ := Proof.encodeTree_decodeTree e
      refine ⟨ba_ext ?_, ?_, h2⟩
      · rw [encode_toList, hb]; simp [Obj.type, Obj.body, h1]
      · simpa [Obj.body, h1] using hB
  | commit =>
    cases e : decodeHeaded B with
    | none => simp [decodeBody, e] at hd
    | some c =>
      simp only [decodeBody, e, Option.map_some, Option.some.injEq] at hd; subst hd
      obtain ⟨h1, h2⟩ := Proof.encode_decodeHeaded e
      refine ⟨ba_ext ?_, ?_, h2⟩
      · rw [encode_toList, hb]; simp [Obj.type, Obj.body, h1]
      · simpa [Obj.body, h1] using hB
  | tag =>
    cases e : decodeHeaded B with
    | none => simp [decodeBody, e] at hd
    | some c =>
      simp only [decodeBody, e, Option.map_some, Option.some.injEq] at hd; subst hd
      obtain ⟨h1, h2⟩ := Proof.encode_decodeHeaded e
      refine ⟨ba_ext ?_, ?_, h2⟩
      · rw [encode_toList, hb]; simp [Obj.type, Obj.body, h1]
      · simpa [Obj.body, h1] using hB

theorem encode_decode {hl : Nat} {b : ByteArray} {o : Obj} (h : Obj.decode hl b = some o) :
    o.encode = b := (decode_sound h).1

theorem decode_type {hl : Nat} {b : ByteArray} {o : Obj} (h : Obj.decode hl b = some o) :
    Obj.WF hl o := (decode_sound h).2

#print axioms decode_encode
#print axioms encode_decode
#print axioms decode_type
#print axioms linesFields_fieldsLines
#print axioms fieldsLines_linesFields
#print axioms hex_unhex

end Mochi.Git
