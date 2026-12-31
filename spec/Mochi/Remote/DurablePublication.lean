import Mochi.Remote.DaemonReplyB
import Mochi.Remote.Daemon
import Mochi.Remote.Publication
import Mochi.Crash.Main
import Mochi.Impl.Fast.Proof.CkptFull

namespace Mochi.Remote.Publication
open Mochi Mochi.Impl Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot Mochi.Publication
open Mochi.Crash (Batch Allowed issued Obs wal Exec)

/-- The stronger induction hypothesis is already available at a checked seed. -/
theorem reachable_seed {o l s} (h : FGood o l s) : DocReach s := by
  obtain ⟨r,run,sim⟩ := h.ghost
  exact ⟨h.inv,r,sim,run⟩

/-- Observation law. Both the serving view and every newly numbered
checkout survive the gate at their actual recovery cut. -/
def Published (check : Image → Image → Prop) (s : FState) (a z : Root) (t : FState) : Prop :=
  t.Inv ∧ Justified (LandAdmission.protectedState s) s.main.toList a z t ∧
  ∃ v, observed t = some v ∧ (v = a ∨ v = z) ∧ check (source a.image) (source v.image)

theorem justified_publish {s t : FState} {a z : Root} {check : Image → Image → Prop}
    (refl : ∀ x, check x x) (green : check (source a.image) (source z.image))
    (h : Justified (LandAdmission.protectedState s) s.main.toList a z t) (reach : DocReach t) :
    Published check s a z t := by
  refine ⟨reach.1,h,?_⟩
  rcases h.2 with ⟨_,old⟩ | ⟨_,new,_⟩
  · exact ⟨a,old,.inl rfl,refl _⟩
  · exact ⟨z,new,.inr rfl,green⟩

private theorem final_cut {hist : List (Batch × Bool)} {b ack os rs}
    (h : Allowed (hist ++ [(b,ack)]) os rs) :
    ∃ u v xs ys, Allowed hist u v ∧ os = u ++ xs ∧ rs = v ++ ys ∧
      Cut b xs ys ∧ (ack = true → xs = b.objs ∧ ys = b.recs) := by
  generalize eq : hist ++ [(b,ack)] = l at h
  cases h with
  | nil => simp at eq
  | @snoc iss u v c seen q p prior _ _ whole objects =>
    have len : hist.length = iss.length := by simpa using congrArg List.length eq
    have same := List.append_inj_left eq len
    subst iss
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨u,v,_,_,prior,rfl,rfl,⟨q,p,rfl,rfl,objects⟩,?_⟩
    intro acknowledged
    obtain ⟨hq,hp⟩ := whole acknowledged
    simp [hq,hp]

/-- Exactly the bytes of a completed history. No torn prefix is assumed
to be a complete acknowledged batch. -/
private theorem settled {hist : List (Batch × Bool)} {os rs}
    (h : Allowed hist os rs) (all : ∀ j ∈ hist, j.2 = true) :
    os = hist.flatMap (·.1.objs) ∧ rs = hist.flatMap (·.1.recs) := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @snoc iss u v c seen q p prior _ _ whole _ ih =>
    obtain ⟨ho,hl⟩ := ih (fun j hj => all j (List.mem_append_left _ hj))
    obtain ⟨hq,hp⟩ := whole (all (c,seen) (by simp))
    simp [ho,hl,hq,hp]

section
open Mochi.Crash Mochi.Crash.Proof

private theorem same_bytes {fs f x y} (a : Durable fs f x) (b : Durable fs f y) : x = y := by
  obtain ⟨i,hi,_,hx⟩ := a
  obtain ⟨j,hj,_,hy⟩ := b
  cases Option.some.inj (hi.symm.trans hj)
  exact congrArg File.cache (hx.symm.trans hy)

/-- At a receive the previous history can be represented by one whole
ghost batch. Its data are the actual durable files, including whatever
survived a previous crash. This changes neither file nor any WAL step. -/
private theorem rebase {fs : FS} {hist lo ll}
    (start : Exec wal (wal.boot, FS.empty) hist (.serve lo ll,fs))
    {o l} (obj : Durable fs objF o) (log : Durable fs logF l) :
    ∃ seed : Batch, o = frames seed.objs ∧ l = frames seed.recs ∧
      T10Inv (.serve lo ll) fs [.begin seed, .ack] := by
  obtain ⟨⟨_,_,_,⟨_,gs,root,dirty,os,rs,⟨_,_,quiet,ho,hr,_,_⟩,hlo,hll⟩,_⟩,_,_⟩ := t10_inv start
  let b : Batch := ⟨os,rs⟩
  have oo : OOK [(b,true,true)] os := ook_full (b := b) .nil
  have rr : ROK [(b,true,true)] rs := rok_full (b := b) .nil
  have rd := (root_true root (by simp [Early])).2
  have absent (pre post : List Obs) (xs ys) :
      [Obs.begin b, .ack] ≠ pre ++ .recovered xs ys :: post := by
    intro eq
    have mem : Obs.recovered xs ys ∈ [Obs.begin b, .ack] := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
    simp at mem
  refine ⟨b,same_bytes obj ho,same_bytes log hr,
    ⟨[(b,true,true)],(os,rs),rfl,
      ⟨⟨?_,?_⟩,gs,root,dirty,os,rs,
        ⟨oo,rr,quiet,ho,hr,List.prefix_refl _,List.prefix_refl _⟩,hlo,hll⟩,?_⟩,?_,?_⟩
  · intro c hc
    rw [readable_durable rd quiet objF_mem ho hc,readLog_frames]
    exact ⟨oo,List.prefix_refl _⟩
  · intro c hc
    rw [readable_durable rd quiet logF_mem hr hc,readLog_frames]
    exact ⟨rr,List.prefix_refl _⟩
  · intro p q x y e; exact (absent p q x y e).elim
  · intro p q x y e; exact (absent p q x y e).elim
  · intro p m q x y u v e
    rw [List.append_assoc,List.cons_append] at e
    exact (absent p _ x y e).elim

/-- Local T10. From any reachable receive, the next recovery after
one batch, with any silent crashes, extends the actual files by a cut. -/
theorem durable {fs : FS} {hist lo ll}
    (start : Exec wal (wal.boot, FS.empty) hist (.serve lo ll,fs))
    {o l} (obj : Durable fs objF o) (log : Durable fs logF l)
    {b : Batch} {ack : Bool} {os rs post cfg}
    (run : Exec wal (.serve lo ll,fs)
      ((.begin b :: (if ack then [.ack] else [])) ++ .recovered os rs :: post) cfg) :
    ∃ xs ys, frames os = o ++ frames xs ∧ frames rs = l ++ frames ys ∧
      Cut b xs ys ∧ (ack = true → xs = b.objs ∧ ys = b.recs) := by
  obtain ⟨seed,rfl,rfl,init⟩ := rebase start obj log
  have h := crash_adequacy wal T10Inv
    (fun _ _ _ _ _ _ _ hi hn hs => t10_call hi hn hs)
    (fun _ _ _ _ _ hi hn => t10_recv hi hn)
    (fun _ _ _ _ _ hi hn => t10_emit hi hn)
    (fun _ _ _ _ hi hc => t10_crash hi hc) run _ init
  have allowed : Allowed ([(seed,true)] ++ [(b,ack)]) os rs := by
    have e := h.2.1 ([.begin seed,.ack] ++ (.begin b :: (if ack then [.ack] else []))) post os rs
      (List.append_assoc _ _ _).symm
    cases ack <;> exact e
  obtain ⟨u,v,xs,ys,prior,rfl,rfl,cut,whole⟩ := final_cut allowed
  obtain ⟨rfl,rfl⟩ := settled prior (by simp)
  exact ⟨xs,ys,by simp [Crash.Proof.frames_append],by simp [Crash.Proof.frames_append],cut,whole⟩

end
#print axioms durable

/-- Admission at a reachable receive, including one following failed,
unacknowledged earlier turns. The bytes must be the writer's durable basis. -/
theorem decision_recovery {fs : Crash.FS} {hist lo ll}
    (start : Exec wal (wal.boot, Crash.FS.empty) hist (.serve lo ll,fs))
    {b : Batch} {ack : Bool} {os rs post cfg}
    (run : Exec wal (.serve lo ll,fs)
      ((.begin b :: (if ack then [.ack] else [])) ++ .recovered os rs :: post) cfg)
    {D : StoreRd} {s : FState} {ob lb : ByteArray}
    (obj : Crash.Proof.Durable fs Crash.objF ob.toList)
    (log : Crash.Proof.Durable fs Crash.logF lb.toList)
    (hl : FState.loadB ob lb = .ok s) (valid : DocReach s) (hD : D.Agrees s)
    {w : Writer}
    {check : Image → Image → Prop} (refl : ∀ x, check x x)
    {key receipt} (trusted : Trusted check receipt)
    {ix : Index} (admitted : decision w (.ok D) b key receipt ix = none)
    (htab : ix.Valid D.reads s) :
    ∃ a q z t, observed s = some a ∧ target a w = some q ∧
      Mochi.Publication.Step (Policed s check) a q z ∧
      FState.load (frames os) (frames rs) = .ok t ∧ DocReach t ∧ Published (Policed s check) s a z t ∧
      (ack = true → observed t = some z) := by
  obtain ⟨a,q,z,old,asked,_,green,cuts,_⟩ :=
    refines hl valid hD refl trusted admitted htab
  obtain ⟨xs,ys,ho,hlg,cut,whole⟩ := durable start obj log run
  obtain ⟨t,load,reach,views,full⟩ := cuts xs ys cut
  rw [ho,hlg]
  exact ⟨a,q,z,t,old,asked,green,load,reach,justified_publish (fun x _ => refl x) green.2.2 views reach,
    fun acked => full (whole acked).1 (whole acked).2⟩

#print axioms decision_recovery

/-- Close the other side of the diagram: the actual packed snapshot installed
on ack, including its object overlay, agrees with loading the durable frames.
This is enough to reuse the invariant at the next turn. -/
theorem installed {S : RdMachine.SnapF} {p : PlanReplyB.Packed} {b : Batch}
    (hb : p.batch = some b) {s : FState} {D : StoreRd}
    (hl : FState.loadB S.bytes S.l = .ok s) (valid : DocReach s)
    (read : S.rd = .ok D) (ag : D.Agrees s)
    {a z : Root} (h : Reopens S.bytes.toList S.l.toList s a z b)
    (prov boot log seed) :
    let T := DaemonReplyB.after (AfterLookup.ops prov none boot log seed) S p
    ∃ t E, FState.loadB T.bytes T.l = .ok t ∧ DocReach t ∧ T.rd = .ok E ∧
      E.Agrees t ∧ observe E.reads = some z := by
  obtain ⟨t,ht,_,reach,view⟩ := h.successor
  have agree := StoreRd.after_sound hl valid.1 ag b.objs b.recs
  have full := ht
  rw [loadB_eq] at hl
  rw [load_append hl] at ht
  rw [ht] at agree
  cases he : D.after b.objs b.recs with
  | error e => rw [he] at agree; exact agree.elim
  | ok E =>
    rw [he] at agree
    have good : E.Agrees t := agree
    refine ⟨t,E,?_,reach,?_,good,(observe_eq good.reads).trans view⟩
    · simp only [DaemonReplyB.after,hb,RdMachine.SnapF.extendBy,
        RdMachine.SnapF.bytes,loadB_eq,BA.toList_append,BA.toList_toByteArray] at full ⊢
      simpa only [List.append_assoc] using full
    · simp only [DaemonReplyB.after,hb,RdMachine.SnapF.extendBy,read,Except.bind]
      change AfterLookup.after D b.objs b.recs = .ok E
      exact (AfterLookup.after_eq _ _ _).trans he

/-- Even when later requests intervene, the acknowledged batch of a
delivered daemon plan is retained whole at each later recovery. -/
theorem retain {mk fs evs os} (hr : DRun mk dInit fs evs)
    (trace : Crash.CliTrace Crash.FS.empty os) {p : Plan} {b : Batch}
    (hp : p.batch = some b) {epre epost S}
    (he : evs = epre ++ .deliver p S :: epost)
    {pre mid post : List Obs} {objs recs : List Bytes}
    (hos : os = pre ++ dObs evs ++ mid ++ .recovered objs recs :: post) :
    b.objs <:+: objs ∧ b.recs <:+: recs := by
  obtain ⟨pre',rfl⟩ := daemon_acked hr epre p S epost b he hp
  subst evs
  refine acked_survives trace (pre ++ dObs pre') (dObs epost ++ mid) post objs recs ?_
  rw [hos]
  simp [dObs,List.filterMap_append]

#print axioms installed
#print axioms retain
end Mochi.Remote.Publication
