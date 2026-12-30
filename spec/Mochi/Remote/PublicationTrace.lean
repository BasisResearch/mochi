import Mochi.Remote.DurablePublication
import Mochi.Remote.PublicationIO

namespace Mochi.Remote.Publication
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Foot Mochi.Publication
open Mochi.Crash (Batch Obs Ctl FS Ret Call wal Exec walNext)
open DaemonReplyB (State)
open PlanReplyB (Packed)

/-- The actual interpreter calls sys. The only filesystem premise is about
one call at a time. The law makes no assertion about progress or scheduling. -/
abbrev Performs := FS → Call → IO Ret → Ret → FS → Prop

def Faithful (performs : Performs) : Prop :=
  ∀ {fs x r fs'}, performs fs x (sys x) r fs' → Crash.Step fs x r fs'

/-- A single invocation after the checked receive. The observations record
the shell calls, their replies and any loss of the process before recovery. -/
inductive ShellRun (performs : Performs) : Ctl → FS → List Obs → Ctl × FS → Prop
  | stop {c fs} : ShellRun performs c fs [] (c,fs)
  | call {c fs x k r fs' os cfg} :
      walNext c = .call x k → performs fs x (sys x) r fs' →
      ShellRun performs (k r) fs' os cfg → ShellRun performs c fs os cfg
  | emit {c fs o k os cfg} : walNext c = .emit o k →
      ShellRun performs k fs os cfg → ShellRun performs c fs (o :: os) cfg
  | crash {c fs fs' os cfg} : Crash.Crash fs fs' →
      ShellRun performs .bootO fs' os cfg → ShellRun performs c fs os cfg

theorem ShellRun.exec {performs c fs os cfg} (sound : Faithful performs)
    (h : ShellRun performs c fs os cfg) : Exec wal (c,fs) os cfg := by
  induction h with
  | stop => exact .refl
  | call step io _ ih => exact .call step (sound io) ih
  | emit step _ ih => exact .emit step ih
  | crash fault _ ih => exact .crash fault ih

/-- Between dispatch and begin the actual packed plan cannot be substituted.
The same p is held for ack. The rejected continuation does not enter begin. -/
theorem packed_receive (F plan lo ll S p b) (hb : p.batch = some b) :
    DaemonReplyB.next F plan (.wal (.serve lo ll) (some S) (some p) false) =
      .recv b (.wal (.begin lo ll b) (some S) (some p) false) := by
  simp [DaemonReplyB.next,walNext,hb]

theorem packed_ack (F plan lo ll S p b) :
    let T := DaemonReplyB.after F S p
    DaemonReplyB.next F plan (.wal (.ack lo ll b) (some S) (some p) true) =
      .emit .ack (.reply p T (.wal (.unmarkB lo (ll + (frames b.recs).length)) (some T) none false)) := by
  rfl

/-- The dispatched effect is either precisely the caller's refusal or
the continuation on the admitted batch. The latter case entails atomic
publication through the next recovery for every faithful syscall run. -/
theorem shell_refinement {α : Type} {fs : FS} {hist lo ll}
    (start : Exec wal (wal.boot, FS.empty) hist (.serve lo ll,fs))
    {D : StoreRd} {s : FState} {ob lb : ByteArray}
    (obj : Crash.Proof.Durable fs Crash.objF ob.toList)
    (log : Crash.Proof.Durable fs Crash.logF lb.toList)
    (hl : FState.loadB ob lb = .ok s) (valid : DocReach s) (hD : D.Agrees s)
    (protectedRoot : RequiredMerge.pinned D.reads = true)
    {check : Image → Image → Prop} (refl : ∀ x, check x x)
    {receipt} (trusted : Trusted check receipt)
    (w : Writer) (b : Batch) (key : Nat × Nat)
    (deny : Resp → IO α) (send : Batch → IO α) {ix : Index} (htab : ix.Valid D.reads s) :
    let action := dispatch w (.ok D) b key receipt deny send ix
    (∃ e, decision w (.ok D) b key receipt ix = some e ∧ action = deny e) ∨
    (action = send b ∧ ∀ {performs ack os rs cfg}, Faithful performs →
      ShellRun performs (.begin lo ll b) fs
        ((.begin b :: (if ack = true then [.ack] else [])) ++ [.recovered os rs]) cfg →
      ∃ a q z t, observed s = some a ∧ target a w = some q ∧
        Mochi.Publication.Step check a q z ∧
        FState.load (frames os) (frames rs) = .ok t ∧ DocReach t ∧ Published check s a z t ∧
        (ack = true → observed t = some z)) := by
  rcases dispatch_spec w (.ok D) b key receipt deny send ix with reject | ⟨pass,eq⟩
  · exact .inl reject
  refine .inr ⟨eq,?_⟩
  intro performs ack os rs cfg sound run
  exact decision_recovery (b := b) (ack := ack) (post := []) start
    (.recv (v := b) rfl (run.exec sound)) obj log hl valid hD protectedRoot refl trusted pass htab

#print axioms shell_refinement
#print axioms packed_receive
#print axioms packed_ack
end Mochi.Remote.Publication
