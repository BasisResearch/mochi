import Mochi.Remote.Bundle

/-!
# Every live file's bytes, written straight into the reply (C27-R)

`raws` re-flattened every file, built each file's bytes as a list of numbers and a JSON node per
byte, then printed them (Cove: 6.5 s, +3.3 GB, a 103 MB reply). `rawsS` walks the live files of
`Flat`, reads each file's lines (`rawFl`), and prints its bytes as decimals as it goes
(`numsS_eq`: it is `Json.encS` of `natsJ (bytesOut b)`), so one file's bytes are live at a time.
`rawsS_eq`: the text is `encode` of `answer`'s raws; `readRw_eq`: the reply is `renderB` of
`planOn`'s.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF
open Mochi.Forge.Json

def tailNS : List UInt8 → String → String
  | [], s => s
  | x :: xs, s => tailNS xs (s.push ',' ++ String.ofList (decimal x.toNat))

/-- `natsJ (bytesOut l)`, printed. -/
def numsS : List UInt8 → String → String
  | [], s => s ++ "[]"
  | x :: xs, s => (tailNS xs (s.push '[' ++ String.ofList (decimal x.toNat))).push ']'

theorem tailNS_eq : ∀ (l : List UInt8) (s : String),
    tailNS l s = encTailS (l.map fun u => J.num u.toNat) s
  | [], s => rfl
  | x :: xs, s => by
    simp only [tailNS, List.map_cons, encTailS, encS, tailNS_eq xs]

theorem numsS_eq (l : List UInt8) (s : String) : numsS l s = encS (natsJ (bytesOut l)) s := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [numsS, natsJ, bytesOut, List.map_cons, List.map_map, encS, tailNS_eq]
    rfl

/-- One file's entry: `rawJ (p, b.map bytesOut)`, printed. -/
def rawEntS (p : List String) (b : Option Bytes) (s : String) : String :=
  let t0 := encS (strsJ p) ((strS (s.push '{') "path").push ':')
  let t := (strS (t0.push ',') "raw").push ':'
  (match b with
    | none => t ++ "null"
    | some b => numsS b t).push '}'

theorem rawEntS_eq (p : List String) (b : Option Bytes) (s : String) :
    rawEntS p b s = encS (rawJ (p, b.map bytesOut)) s := by
  cases b with
  | none => simp only [rawEntS, rawJ, optJ, Option.map_none, encS, encObjTailS]
  | some b => simp only [rawEntS, rawJ, optJ, Option.map_some, encS, encObjTailS, numsS_eq]

def entsTailS (st : FState) (fl : Flat) : List (Tree.Inode × List String) → String → String
  | [], s => s
  | x :: xs, s => entsTailS st fl xs (rawEntS x.2 (rawFl st fl x.1) (s.push ','))

/-- The live files' entries, each file's bytes read as it is printed. -/
def entsS (st : FState) (fl : Flat) : List (Tree.Inode × List String) → String → String
  | [], s => s ++ "[]"
  | x :: xs, s => (entsTailS st fl xs (rawEntS x.2 (rawFl st fl x.1) (s.push '['))).push ']'

theorem entsTailS_eq (st : FState) (fl : Flat) : ∀ (l : List (Tree.Inode × List String)) (s : String),
    entsTailS st fl l s =
      encTailS ((l.map fun x => (x.2, (rawFl st fl x.1).map bytesOut)).map rawJ) s
  | [], s => rfl
  | x :: xs, s => by
    simp only [entsTailS, List.map_cons, encTailS, rawEntS_eq, entsTailS_eq st fl xs]

theorem entsS_eq (st : FState) (fl : Flat) (l : List (Tree.Inode × List String)) (s : String) :
    entsS st fl l s = encS (.arr ((l.map fun x => (x.2, (rawFl st fl x.1).map bytesOut)).map rawJ)) s := by
  cases l with
  | nil => rfl
  | cons x xs => simp only [entsS, List.map_cons, encS, rawEntS_eq, entsTailS_eq]

/-- The raws reply's text, without its newline. -/
def rawsS (st : FState) (fl : Flat) : String :=
  (entsS st fl (fl.fs.getD []) ((strS ("".push '{') "raws").push ':')).push '}'

theorem rawFl_live (st : FState) {fs : List (Tree.Inode × List String)} (hfs : Repo.files (srcH st) = some fs)
    {f : Nat} (hf : f ∈ fs.map (·.1)) : rawFl st (Flat.of st) f = Views.rawOf (srcH st) f := by
  unfold rawFl Views.rawOf
  rw [docs_live st hfs hf]

theorem rawsS_eq (st : FState) : rawsS st (Flat.of st) = encode (answer (srcH st) .raws) := by
  rw [encode_eq_encodeS]
  unfold rawsS encodeS
  rw [entsS_eq]
  show _ = encS (.obj [("raws", .arr (((Views.raws (srcH st)).map fun x => (x.1, x.2.map bytesOut)).map rawJ))]) ""
  simp only [encS, encObjTailS]
  congr 4
  unfold Views.raws
  rw [fs_of]
  cases hfs : Repo.files (srcH st) with
  | none => rfl
  | some fs =>
    simp only [Option.getD_some, List.map_map]
    apply List.map_congr_left
    intro x hx
    have hf : x.1 ∈ fs.map (·.1) := List.mem_map.2 ⟨x, hx, rfl⟩
    simp only [Function.comp, rawFl_live st hfs hf]

def usesRw : Req → Bool
  | .forge .raws => true
  | _ => false

def readRw (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) : ByteArray :=
  match req, S.st with
  | .forge .raws, .ok st => sayB rt (rawsS st fl ++ "\n").toUTF8
  | _, _ => renderB rt (planOn now req S).reply

/-- **`readRw` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readRw_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) :
    readRw now rt req S fl = renderB rt (planOn now req S).reply := by
  unfold readRw
  split
  · rename_i st hst
    rw [h st hst, sayB_eq, rawsS_eq]
    simp only [planOn, forgeOn, hst, serveB, serveR_say .raws st rfl, say]
  · rfl

end Mochi.Remote.Flat
