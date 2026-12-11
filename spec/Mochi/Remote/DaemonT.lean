import Mochi.Remote.DaemonR
import Mochi.Impl.Fast.LoadB

/-!
# C27-S4: the daemon machine with the objects held lazily (no copy per landing)

`SnapB.extendBy` builds `S.o ++ frames ..`: while readers hold the snapshot it
replaces, that copies the whole objects file (290 MB on Cove) at every
landing. `SnapT` holds the objects as a base `Thunk` (the bytes at boot, or a
mapping of the file) and a tail of the bytes appended since: a landing appends
to the tail only, and nothing reads the objects unless a plan's fallback
forces them. `SnapT.ofT`: the `SnapB` it stands for. `dNextT` is `dNextR`'s
text over `SnapT`; `dNextT_toB`: each step is `dNextR`'s on the snapshots it
stands for, so every run is a run of `dNextR` with the same events
(`drunT_drunR`), and every theorem about those runs holds for it.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open Crash (Batch Obs Ctl walNext loadedOf Call Ret)

structure SnapT where
  /-- The objects file's bytes at boot (or a mapping of it). -/
  o : Thunk ByteArray
  /-- The objects' bytes appended since. -/
  ot : ByteArray
  l : ByteArray
  st : Except String FState

def SnapT.bytes (S : SnapT) : ByteArray := S.o.get ++ S.ot

/-- The array snapshot `S` stands for. -/
def SnapT.ofT (S : SnapT) : SnapB := ⟨S.bytes, S.l, S.st⟩

def SnapT.boot (co cl : Bytes) : SnapT :=
  ⟨Thunk.pure co.toByteArray, .empty, cl.toByteArray, FState.load co cl⟩

def SnapT.extendBy (S : SnapT) (b : Batch) : SnapT :=
  ⟨S.o, S.ot ++ (frames b.objs).toByteArray, S.l ++ (frames b.recs).toByteArray, S.st.bind (·.extend b.objs b.recs)⟩

def SnapT.after (S : SnapT) (p : Plan) : SnapT :=
  match p.batch with
  | some b => S.extendBy b
  | none => S

theorem ba_append_assoc (a b c : ByteArray) : a ++ b ++ c = a ++ (b ++ c) := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  simp only [ba_toList_append, List.append_assoc]

theorem ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  simp only [ba_toList_append]
  simp [Mochi.Impl.BA.toList_eq]

theorem ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  simp only [ba_toList_append]
  simp [Mochi.Impl.BA.toList_eq]

@[simp] theorem SnapT.boot_ofT (co cl : Bytes) : (SnapT.boot co cl).ofT = SnapB.boot co cl := by
  simp only [SnapT.boot, SnapT.ofT, SnapT.bytes, SnapB.boot, ba_append_empty]; rfl

@[simp] theorem SnapT.after_ofT (S : SnapT) (p : Plan) : (S.after p).ofT = S.ofT.after p := by
  unfold SnapT.after SnapB.after
  cases p.batch with
  | none => rfl
  | some b => simp only [SnapT.extendBy, SnapB.extendBy, SnapT.ofT, SnapT.bytes, ba_append_assoc]

/-! ## The machine over `SnapT` -/

inductive DStateT where
  | wal (c : Ctl) (S : Option SnapT) (pend : Option Plan) (begun : Bool)
  | pub (S : SnapT) (k : DStateT)
  | reply (p : Plan) (S : SnapT) (k : DStateT)
  | refuse (r : Resp) (k : DStateT)
  | stopped (r : Option Resp)

inductive DActT where
  | call (x : Call) (k : Ret → DStateT)
  | emit (o : Obs) (k : DStateT)
  | recv (b : Batch) (k : DStateT)
  | wait (k : Nat × ReqB → DStateT)
  | publish (S : SnapT) (k : DStateT)
  | deliver (p : Plan) (S : SnapT) (k : DStateT)
  | refuse (r : Resp) (k : DStateT)
  | done (r : Option Resp)

/-- `dNextR` over `SnapT`. -/
def dNextT (mk : Nat → ReqB → SnapT → Plan) : DStateT → DActT
  | .pub S k => .publish S k
  | .reply p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .stopped r => .done r
  | .wal c S pend begun =>
    match walNext c with
    | .call x k => .call x fun r => .wal (k r) S pend begun
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.stopped none)
      | some (co, cl) =>
        .emit (.recovered o r) (.pub (SnapT.boot co cl) (.wal k (some (SnapT.boot co cl)) none false))
    | .emit (.begin b) k => .emit (.begin b) (.wal k S pend true)
    | .emit .ack k =>
      match pend, S with
      | some p, some S0 => .emit .ack (.reply p (S0.after p) (.wal k (some (S0.after p)) none false))
      | _, _ => .emit .ack (.wal k S none false)
    | .recv k =>
      match S, pend, begun with
      | some S0, none, _ => .wait fun x =>
        let p := mk x.1 x.2 S0
        match p.batch with
        | none => .reply p S0 (.wal c (some S0) none false)
        | some _ => .wal c (some S0) (some p) false
      | some S0, some p, false =>
        match p.batch with
        | some b => .recv b (.wal (k b) (some S0) (some p) false)
        | none => .done none
      | some S0, some _, true => .refuse notDurable (.wal c (some S0) none false)
      | none, _, _ => .done none
    | .stop => .done (pend.map fun _ => stopResp)

def toBS : DStateT → DStateB
  | .wal c S pend begun => .wal c (S.map SnapT.ofT) pend begun
  | .pub S k => .pub S.ofT (toBS k)
  | .reply p S k => .reply p S.ofT (toBS k)
  | .refuse r k => .refuse r (toBS k)
  | .stopped r => .stopped r

def toBA : DActT → DActR
  | .call x k => .call x (toBS ∘ k)
  | .emit o k => .emit o (toBS k)
  | .recv b k => .recv b (toBS k)
  | .wait k => .wait (toBS ∘ k)
  | .publish S k => .publish S.ofT (toBS k)
  | .deliver p S k => .deliver p S.ofT (toBS k)
  | .refuse r k => .refuse r (toBS k)
  | .done r => .done r

/-- **Each step is `dNextR`'s** on the snapshots it stands for. -/
theorem dNextT_toB {mkT : Nat → ReqB → SnapT → Plan} {mk : Nat → ReqB → SnapB → Plan}
    (hmk : ∀ now req S, mkT now req S = mk now req S.ofT) (s : DStateT) :
    dNextR mk (toBS s) = toBA (dNextT mkT s) := by
  cases s with
  | pub S k => rfl
  | reply p S k => rfl
  | refuse r k => rfl
  | stopped r => rfl
  | wal c S pend begun =>
    simp only [toBS, dNextR, dNextT]
    cases hw : walNext c with
    | call x k => simp only [toBA]; rfl
    | emit o k =>
      cases o with
      | recovered o r =>
        dsimp only
        cases loadedOf c with
        | none => rfl
        | some x => obtain ⟨co, cl⟩ := x; simp only [toBA, toBS, SnapT.boot_ofT, Option.map_some]
      | «begin» b => rfl
      | ack =>
        dsimp only
        cases pend with
        | none => cases S <;> rfl
        | some p => cases S with
          | none => rfl
          | some S0 => simp only [Option.map_some, toBA, toBS, SnapT.after_ofT]
    | recv k =>
      dsimp only
      cases S with
      | none => rfl
      | some S0 =>
        simp only [Option.map_some]
        cases pend with
        | none =>
          simp only [toBA]
          congr 1
          funext x
          simp only [Function.comp, hmk]
          cases (mk x.1 x.2 S0.ofT).batch <;> rfl
        | some p =>
          cases begun with
          | false => cases hb : p.batch <;> simp [hb, toBA, toBS]
          | true => simp [toBA, toBS]
    | stop => rfl

inductive DEvT where
  | obs (o : Obs)
  | publish (S : SnapT)
  | deliver (p : Plan) (S : SnapT)
  | refuse (r : Resp)
  | done (r : Option Resp)

def toEvB : DEvT → DEvB
  | .obs o => .obs o
  | .publish S => .publish S.ofT
  | .deliver p S => .deliver p S.ofT
  | .refuse r => .refuse r
  | .done r => .done r

inductive DRunT (mk : Nat → ReqB → SnapT → Plan) : DStateT → Crash.FS → List DEvT → Prop
  | call {s fs x k r fs' evs} : dNextT mk s = .call x k → Crash.Step fs x r fs' → DRunT mk (k r) fs' evs →
      DRunT mk s fs evs
  | emit {s fs o k evs} : dNextT mk s = .emit o k → DRunT mk k fs evs → DRunT mk s fs (.obs o :: evs)
  | recv {s fs b k evs} : dNextT mk s = .recv b k → DRunT mk k fs evs → DRunT mk s fs evs
  | wait {s fs k evs} (x : Nat × ReqB) : dNextT mk s = .wait k → DRunT mk (k x) fs evs → DRunT mk s fs evs
  | publish {s fs S k evs} : dNextT mk s = .publish S k → DRunT mk k fs evs → DRunT mk s fs (.publish S :: evs)
  | deliver {s fs p S k evs} : dNextT mk s = .deliver p S k → DRunT mk k fs evs →
      DRunT mk s fs (.deliver p S :: evs)
  | refuse {s fs r k evs} : dNextT mk s = .refuse r k → DRunT mk k fs evs → DRunT mk s fs (.refuse r :: evs)
  | done {s fs r} : dNextT mk s = .done r → DRunT mk s fs [.done r]
  | cut {s fs} : DRunT mk s fs []

/-- **Every run of the lazy-objects machine is a run of `dNextR`** (hence of `dNextB`,
`drunR_drunB`, and of `dNext`, `drunB_drun`), with the same events read as array snapshots. -/
theorem drunT_drunR {mkT : Nat → ReqB → SnapT → Plan} {mk : Nat → ReqB → SnapB → Plan}
    (hmk : ∀ now req S, mkT now req S = mk now req S.ofT) {s fs evs} (h : DRunT mkT s fs evs) :
    DRunR mk (toBS s) fs (evs.map toEvB) := by
  induction h with
  | call hn hs _ ih => exact .call (by rw [dNextT_toB hmk, hn]; rfl) hs ih
  | emit hn _ ih => exact .emit (by rw [dNextT_toB hmk, hn]; rfl) ih
  | recv hn _ ih => exact .recv (by rw [dNextT_toB hmk, hn]; rfl) ih
  | wait x hn _ ih => exact .wait x (by rw [dNextT_toB hmk, hn]; rfl) ih
  | publish hn _ ih => exact .publish (by rw [dNextT_toB hmk, hn]; rfl) ih
  | deliver hn _ ih => exact .deliver (by rw [dNextT_toB hmk, hn]; rfl) ih
  | refuse hn _ ih => exact .refuse (by rw [dNextT_toB hmk, hn]; rfl) ih
  | done hn => exact .done (by rw [dNextT_toB hmk, hn]; rfl)
  | cut => exact .cut

def dInitT : DStateT := .wal .bootO none none false

theorem dInitT_toB : toBS dInitT = dInitB := rfl

end Mochi.Remote
