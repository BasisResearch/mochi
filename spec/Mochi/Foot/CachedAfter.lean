import Mochi.Foot.CachedStore

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Disk

/-- Materialize a key's op lookup before the extension builds its closures. -/
@[noinline] def keyStore (D : StoreRd) (p : Path) : StoreRd :=
  {D with reads := keyReads D.reads p}

theorem keyStore_eq {D : StoreRd} {st : FState} (I : st.Inv) (hD : D.Agrees st)
    (p : Path) : keyStore D p = D := by
  unfold keyStore
  rw [keyReads_eq I hD.reads]

def afterAtKey (D : StoreRd) (xs ys : List Bytes) (fallback : StoreRd) (p : Path) : Rd :=
  match (keyStore D p).after xs ys with
  | .ok next => next.reads
  | .error _ => fallback.reads

theorem afterAtKey_eq {D next : StoreRd} {st : FState} (I : st.Inv) (hD : D.Agrees st)
    {xs ys : List Bytes} (ha : D.after xs ys = .ok next) (p : Path) :
    afterAtKey D xs ys next p = next.reads := by
  unfold afterAtKey
  rw [keyStore_eq I hD,ha]

/-- Keep the ordinary extension's metadata and errors. Only a requested line
key reconstructs its graphs with a prepared op lookup; tree reads stay shared. -/
def afterKeyReads (D : StoreRd) (xs ys : List Bytes) : Except String StoreRd :=
  match D.after xs ys with
  | .error e => .error e
  | .ok next => .ok {next with reads := {next.reads with
      head := fun p => if p.isEmpty then next.reads.head p
        else (afterAtKey D xs ys next p).head p
      snap := fun i p => if p.isEmpty then next.reads.snap i p
        else (afterAtKey D xs ys next p).snap i p}}

theorem afterKeyReads_eq {D : StoreRd} {st : FState} (I : st.Inv) (hD : D.Agrees st)
    (xs ys : List Bytes) : afterKeyReads D xs ys = D.after xs ys := by
  unfold afterKeyReads
  cases ha : D.after xs ys with
  | error e => rfl
  | ok next =>
    simp only [afterAtKey_eq I hD ha,ite_self]

def opsCachedAfter (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : RdMachine.FOps :=
  {RdMachine.opsGuarded prov rows objects log D with
    after := fun R b => afterKeyReads R b.objs b.recs}

theorem opsCachedAfter_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    RdMachine.FOk2 (opsCachedAfter prov rows objects log D)
      (fun now req T => TreeGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  have H := RdMachine.opsGuarded_sound prov rows hl hD
  refine ⟨H.boot,?_,H.plan⟩
  intro R st ob lb b hl I hR
  change StoreReadsFor (afterKeyReads R b.objs b.recs) (st.extend b.objs b.recs)
  rw [afterKeyReads_eq I hR]
  exact StoreRd.after_sound hl I hR b.objs b.recs

theorem opsCachedAfterPrepared_sound (prov rows) {D : RdTables} {textIndex : Option Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    RdMachine.FOk2 (opsCachedAfter prov rows objects log (preparedStoreCached D textIndex))
      (fun now req T => TreeGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [preparedStoreCached_eq]
  exact opsCachedAfter_sound prov rows hl (preparedStore_agrees hl I hD hT)

#print axioms afterKeyReads_eq
#print axioms opsCachedAfterPrepared_sound
end Mochi.Foot
