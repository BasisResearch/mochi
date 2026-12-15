import Mochi.Foot.ForgeAllRead

namespace Mochi.Foot.RawStream
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo

def tail {α : Type} (f : α → Json.J) : List α → String → String
  | [],s => s
  | x::xs,s => tail f xs (Json.encS (f x) (s.push ','))

def array {α : Type} (f : α → Json.J) (xs : List α) (s : String) : String :=
  match xs with
  | [] => s ++ "[]"
  | x::xs => (tail f xs (Json.encS (f x) (s.push '['))).push ']'

theorem tail_eq {α : Type} (f : α → Json.J) (xs : List α) (s : String) :
    tail f xs s = Json.encTailS (xs.map f) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [tail,List.map_cons,Json.encTailS,ih]

theorem array_eq {α : Type} (f : α → Json.J) (xs : List α) (s : String) :
    array f xs s = Json.encS (.arr (xs.map f)) s := by
  cases xs <;> simp only [array,List.map_nil,List.map_cons,Json.encS,tail_eq]

def encode (src : Repo.Src) : String :=
  (array (fun x : Nat × List String =>
    Wire.rawJ (x.2,(Views.rawOf src x.1).map Api.bytesOut))
    ((Repo.files src).getD []) ((Json.strS ("".push '{') "raws").push ':')).push '}'

theorem encode_eq (src : Repo.Src) : encode src = Wire.encode (Api.answer src .raws) := by
  rw [Wire.encode_eq_encodeS]
  simp only [encode,array_eq,Wire.encodeS,Api.answer,Views.raws,List.map_map,
    Wire.toJ,Json.encS,Json.encObjTailS]
  rfl

#print axioms tail_eq
#print axioms array_eq
#print axioms encode_eq

def tailUsing {α : Type} (emit : α → String → String) : List α → String → String
  | [],s => s
  | x::xs,s => tailUsing emit xs (emit x (s.push ','))

def arrayUsing {α : Type} (emit : α → String → String) (xs : List α) (s : String) : String :=
  match xs with
  | [] => s ++ "[]"
  | x::xs => (tailUsing emit xs (emit x (s.push '['))).push ']'

theorem tailUsing_eq {α : Type} (emit : α → String → String) (f : α → Json.J)
    (hf : ∀ x s, emit x s = Json.encS (f x) s) (xs : List α) (s : String) :
    tailUsing emit xs s = Json.encTailS (xs.map f) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [tailUsing,List.map_cons,Json.encTailS,hf,ih]

theorem arrayUsing_eq {α : Type} (emit : α → String → String) (f : α → Json.J)
    (hf : ∀ x s, emit x s = Json.encS (f x) s) (xs : List α) (s : String) :
    arrayUsing emit xs s = Json.encS (.arr (xs.map f)) s := by
  cases xs <;> simp only [arrayUsing,List.map_nil,List.map_cons,Json.encS,hf,tailUsing_eq emit f hf]

def row (src : Repo.Src) (fp : Nat × List String) (s : String) : String :=
  let rawHead := Json.encS (Wire.strsJ fp.2) ((Json.strS (s.push '{') "path").push ':')
  let rawHead := (Json.strS (rawHead.push ',') "raw").push ':'
  match Views.rawOf src fp.1 with
  | none => (rawHead ++ "null").push '}'
  | some bs => (array (fun b : UInt8 => Json.J.num b.toNat) bs rawHead).push '}'

theorem row_eq (src : Repo.Src) (fp : Nat × List String) (s : String) :
    row src fp s = Json.encS (Wire.rawJ (fp.2,(Views.rawOf src fp.1).map Api.bytesOut)) s := by
  unfold row Wire.rawJ
  simp only [Json.encS,Json.encObjTailS]
  cases Views.rawOf src fp.1 <;>
    simp only [Option.map_none,Option.map_some,Wire.optJ,Wire.natsJ,Api.bytesOut,
      array_eq,List.map_map,Function.comp_def,Json.encS,Json.encObjTailS]

def encodeBytes (src : Repo.Src) : String :=
  (arrayUsing (row src) ((Repo.files src).getD [])
    ((Json.strS ("".push '{') "raws").push ':')).push '}'

theorem encodeBytes_eq (src : Repo.Src) : encodeBytes src = Wire.encode (Api.answer src .raws) := by
  rw [←encode_eq]
  unfold encodeBytes encode
  rw [arrayUsing_eq _ _ (row_eq src),array_eq]

#print axioms row_eq
#print axioms encodeBytes_eq
end Mochi.Foot.RawStream
