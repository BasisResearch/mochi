import Mochi.Foot.PublicationIndex
import Mochi.Foot.ReplayObjects
import Mochi.Remote.LoadedReplay
import Mochi.Foot.MappedRefreshQueries
import Mochi.Foot.TreeQueryLand
import Mochi.Foot.LivePathsTab

namespace Mochi.Foot.MappedLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Foot.TreeReadMap Mochi.Foot.MappedRefreshQueries
set_option maxHeartbeats 2000000

/-- Numbered stale landings make several passes over their original
workspace. Build a single flat view at that number in the bounded child.
Head landings keep the existing publication and the established fast path. -/
def historical (tab : Option TabI) (cache : KeyCache) (R N : Rd) (n : Nat) : TabI :=
  match tab with
  | some t => indexed t cache R N n
  | none => buildFlatTab N n

theorem historical_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (g : Tree.Op → Tree.Op) (n : Nat) :
    TabIFor st (some (historical tab cache (TreeQueryReader.known R) (queries g R) n)) := by
  let t := historical tab cache (TreeQueryReader.known R) (queries g R) n
  have he : LocalFlatRead.Exact (queries g R) t := by
    unfold t historical
    cases tab with
    | none => exact LocalFlatRead.build_exact _ _
    | some u =>
      have hu := exact_queries g R u (RefreshFlat.exact_of_OK I hr u (ht u rfl))
      dsimp only [queries]
      rw [indexed_eq hl I (TreeQueryReader.known_agrees hr) cache hc g u hu]
      exact table_exact hl I hr (some u) ht cache hc g n
  intro u hu f ids hit
  cases hu
  rw [← flatFileRd_eq I hr, ← flat_queries g]
  exact he f ids hit

/-- Matching agent, intent and dependencies can require the retry
planner. Skip only the speculative base table. The real byte comparison
and existing compatibility checks still decide the result. -/
def mayRetry (cache : KeyCache) (req : ReqB) (D : StoreRd) (n : Nat) : Bool :=
  match req with
  | .agent (.land ws ag it _ _) _ =>
    D.reads.main.any fun i =>
      match readKeysCache D.reads.obj cache i with
      | some m => m.info.agent == ag.getD (wsId ws) && m.info.intent == it && m.deps == baseDeps (.change n)
      | none => false
  | _ => false

@[noinline] def run (tab : Option TabI) (cache : KeyCache) (n : Nat) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) (D : StoreRd) : Plan :=
  let P := MappedRefreshQueries.prepare tab cache D
  let base := some (historical tab cache P.source.reads P.queries n)
  TreeQueryLand.plan base cache P.queries prov rows now req {S with rd := .ok P.source}

theorem run_eq (tab cache n prov rows now req S T D st)
    (h : RdMachine.RelF2 S T) (I : InvSnap T) (hs : T.st = .ok st)
    (hl : FState.loadB T.bytes T.l = .ok st) (hD : D.Agrees st) (hr : S.rd = .ok D)
    (hc : ∀ A, S.rd = .ok A → cache.Valid A.reads)
    (ht : ∀ s, T.st = .ok s → TabIFor s tab) :
    run tab cache n prov rows now req S D =
      MappedRefreshQueries.reference tab cache prov rows now req S := by
  have hv := hc D hr
  let J := I st hs
  let E : StoreRd := {D with reads := TreeQueryReader.known D.reads}
  let g := TreePastSafe.retain (TreePastIndex.index D.reads)
  let C : RdMachine.SnapF := {S with rd := .ok E}
  have hE : E.Agrees st := ⟨TreeQueryReader.known_agrees hD.reads,hD.objects⟩
  have H := TreeQueryReader.known_safe J hD.reads
  have B := TreePastIndex.bound J hD.reads
  have hq : TreeQueryReader.reader cache D.reads = reader g E.reads :=
    TreeQueryReader.reader_eq cache hl J hD.reads hv
  have hC : RdMachine.RelF2 C T := by
    refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
    change StoreReadsFor (.ok E) T.st
    rw [hs]
    exact hE
  have hk : ∀ A, C.rd = .ok A → cache.Valid A.reads := by
    intro A he
    change Except.ok E = Except.ok A at he
    cases he
    exact hv

  let base := some (historical tab cache E.reads (reader g E.reads) n)
  have hb : ∀ s, T.st = .ok s → TabIFor s base := by
    intro s he
    rw [hs] at he
    cases he
    exact historical_ok hl J hD.reads tab (ht st hs) cache hv g n
  dsimp only [run]
  rw [MappedRefreshQueries.prepare_eq hl J hD tab cache hv]
  change TreeQueryLand.plan (some (historical tab cache E.reads (TreeQueryReader.reader cache D.reads) n))
    cache (TreeQueryReader.reader cache D.reads) prov rows now req C = _
  rw [hq, TreeQueryLand.plan_eq hl J hE _ H B base (hb st hs) cache hv prov rows now req C rfl]
  unfold LocalLand.plan MappedRefreshQueries.reference MappedRefreshQueries.guarded
  rw [LocalLand.inner_eq base cache prov rows now req C T hC I hk hb,
    UFlatRetry.plan_sound base cache prov rows now req C T hC I hk hb,
    AttemptMemo.refresh_eq, RefreshRetreat.plan_sound tab cache prov rows now req S T h I hc ht, hr]
  change ResolveSidesRd.addB req (.ok E) (ResolveSeen.reads req (.ok E) _) = _
  rw [addB_reads_eq hE J, ResolveSeen.reads_eq_loaded hE,
    addB_reads_eq hD J, ResolveSeen.reads_eq_loaded hD]

def stale (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (req : ReqB) (S : RdMachine.SnapF) : Option Nat := do
  let .agent (.land ..) inp := req | none
  guard prov
  let t ← tab
  let .ok D := S.rd | none
  let .change n ← Base.parse inp.base.toList | none
  guard (t.c != n && D.reads.main.contains n && cachedGate cache D.reads)
  -- One normal change (including its mode companion) already has a
  -- cheap linear retreat. Avoid constructing a speculative full table
  -- for it. Keep duplicate validation and non-linear histories separate.
  if n < t.c && t.c ≤ n + 2 then
    if let some fr := retreat cache D.reads n then
      guard (fr.last != t.c || fr.chain.length > 2 || mayRetry cache req D n)
  return n

/-- A retry's field report reads the state before the matching submit.
Keep the objects packed even though the log may need an earlier prefix. -/
def beforeChangeWith (load : ByteArray → Except String FState) (l : Bytes) (c : ChangeId) : Option FState :=
  let recs := readLog l
  match recs.findIdx? (· == (Record.codec Codec.bytes).enc (.land c)) with
  | some (i+1) => (load (frames (recs.take i)).toByteArray).toOption
  | _ => none

def beforeChange (o : ByteArray) := beforeChangeWith (LoadedReplay.load o)

theorem beforeChange_eq (o : ByteArray) (l : Bytes) (c : ChangeId) :
    beforeChange o l c = statePre o.toList l c := by
  simp only [beforeChange,beforeChangeWith,statePre,LoadedReplay.load_eq,loadB_eq,BA.toList_toByteArray]
  generalize (readLog l).findIdx? (· == (Record.codec Codec.bytes).enc (.land c)) = i
  cases i with
  | none => rfl
  | some n => cases n <;> rfl

/-- On a retry at the end of the log, retryActsHWB needs only the log
and the validated state. Do not expand a large unused list of object bytes. -/
def retryReply (pre : ChangeId → Option FState) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws dir : String) (o : ByteArray) (l : Bytes) (st : FState) (b : Base)
    (c : ChangeId) (ex : Extra) : List Action :=
  if (storePrefix [] l c).2 == l then
    retryActsHWB pre inp files j ws dir [] l st b c ex ex
  else retryActsHWB pre inp files j ws dir o.toList l st b c ex ex

theorem retryReply_eq (pre inp files j ws dir o l st b c ex) :
    retryReply pre inp files j ws dir o l st b c ex =
      retryActsHWB pre inp files j ws dir o.toList l st b c ex ex := by
  have h : (storePrefix [] l c).2 = (storePrefix o.toList l c).2 := by
    unfold storePrefix
    dsimp only
    split <;> rfl
  unfold retryReply
  split
  · next he =>
    simp only [retryActsHWB,← h,he,ite_true]
  · rfl

def lookupWith (load : ByteArray → Except String FState) (hot : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (o : ByteArray) (l : Bytes) (st : FState) : Option (List Action) :=
  if !hot then retryLandKPB hot none ws ag it rd j inp files ⟨fun _ => o.toList⟩ ⟨fun _ => l⟩ st else
  let pre := preKH none st
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    (priorLandingWB st pre (ag.getD (wsId ws)) it b files).map fun c =>
      let ex := retryFieldsWB inp files j (beforeChangeWith load l c) b rd fun _ _ _ _ => ([], [], exitOk)
      retryReply pre inp files j (wsId ws) dir o l st b c ex

def lookup (hot : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (o : ByteArray) (l : Bytes) (st : FState) : Option (List Action) :=
  lookupWith (LoadedReplay.load o) hot ws ag it rd j inp files o l st

theorem lookup_eq (hot ws ag it rd j inp files o l st) :
    lookup hot ws ag it rd j inp files o l st =
      retryLandKPB hot none ws ag it rd j inp files ⟨fun _ => o.toList⟩ ⟨fun _ => l⟩ st := by
  cases hot
  · rfl
  · simp only [lookup,lookupWith,retryLandKPB,Bool.not_true,Bool.false_eq_true,ite_false,
      show beforeChangeWith (LoadedReplay.load o) l = beforeChange o l from rfl,
      beforeChange_eq,retryReply_eq,preK]
    <;> rfl

def packedPlanWith (load : ByteArray → Except String FState) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapT) : Plan :=
  match req, S.st with
  | .agent (.land ws ag it rd j) i, .ok st =>
    let inp := {i.meta with now}
    match lookupWith load (prov && hotGate st) ws ag it rd j inp i.files S.bytes S.l.toList st with
    | some acts => actionsPlan acts
    | none => planLandGTU none prov ws ag it rd j inp i.files S
  | _, _ => mkOfGTU prov rows none none now req S

def packedPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapT) : Plan :=
  packedPlanWith (LoadedReplay.load S.bytes) prov rows now req S

theorem packedPlan_eq (prov rows now req S) :
    packedPlan prov rows now req S = mkOfGTU prov rows none none now req S := by
  unfold packedPlan packedPlanWith
  split
  · next ws ag it rd j i st hs =>
    simp only [← show lookup (prov && hotGate st) ws ag it rd j {i.meta with now} i.files S.bytes S.l.toList st =
        lookupWith (LoadedReplay.load S.bytes) (prov && hotGate st) ws ag it rd j {i.meta with now} i.files S.bytes S.l.toList st from rfl,
      lookup_eq,mkOfGTU,planLandXKGTU,fixPlanLandBT,hs]
    rfl
  · rfl

#print axioms beforeChange_eq
#print axioms retryReply_eq
#print axioms packedPlan_eq

/- Reuse the existing retry evaluator only for a matching header. The
   bounded child may need the prefix state for the original change. Avoid
   replaying shared ancestors on every merge during that validation. -/
def retryPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  let reader := Thunk.mk fun _ => ReplayObjects.prepare S.bytes
  let state := match S.rd with
    | .error e => Except.error e
    | .ok _ => reader.get.load S.l
  let p := packedPlanWith reader.get.load prov rows now req ⟨S.o,S.ot,S.l,state⟩
  RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req) (Thunk.pure state) p

theorem retryPlan_eq (prov rows now req S) :
    retryPlan prov rows now req S = RdMachine.compatibilityPlanU prov rows now req S := by
  unfold retryPlan RdMachine.compatibilityPlanU
  have hp (s : Except String FState) :
      packedPlanWith (LoadedReplay.load S.bytes) prov rows now req ⟨S.o,S.ot,S.l,s⟩ =
      mkOfGTU prov rows none none now req ⟨S.o,S.ot,S.l,s⟩ :=
    packedPlan_eq prov rows now req ⟨S.o,S.ot,S.l,s⟩
  simp only [show (Thunk.mk fun _ => ReplayObjects.prepare S.bytes).get.load = LoadedReplay.load S.bytes from
    ReplayObjects.prepare_eq S.bytes,hp]
  rw [RdMachine.guardStateHash_eq, RdMachine.guardStateLinear_eq]
  cases h : S.rd <;> simp only [RdMachine.guardState,h, LoadedReplay.load_eq]

#print axioms retryPlan_eq

def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match stale tab cache prov req S, S.rd with
  | some n, .ok D =>
    if mayRetry cache req D n then
      -- This is the retry evaluator already used by TreeQueryLand.nativePlan.
      -- A header alone never authorizes an append or a replayed reply.
      guarded req S.rd (retryPlan prov rows now req S)
    else run tab cache n prov rows now req S D
  | _, _ => MappedRefreshQueries.plan tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = MappedRefreshQueries.reference tab cache prov rows now req S := by
  unfold plan
  split
  · next n D _ hr =>
    split
    · unfold reference
      rw [retryPlan_eq, AttemptMemo.refresh_eq, RefreshRetreat.plan_sound tab cache prov rows now req S T h I hc ht,
        RdMachine.compatibilityPlanU_sound prov rows now req S T h]
    have hd := h.2.2.2.1
    cases hs : T.st with
    | error e => rw [hr,hs] at hd; exact hd.elim
    | ok st =>
      rw [hr,hs] at hd
      exact run_eq tab cache n prov rows now req S T D st h I hs (h.2.2.2.2 st hs) hd hr hc ht
  · exact MappedRefreshQueries.plan_eq tab cache prov rows now req S T h I hc ht

/-- A mapped daemon's immutable boot cache can lack every append since boot.
Fill missing metadata once for this land attempt, inside its bounded child. -/
def ready (cache : KeyCache) (req : ReqB) (S : RdMachine.SnapF) : KeyCache :=
  match req, S.rd with
  | .agent (.land ..) _, .ok D => PublicationIndex.complete cache D.reads
  | _, _ => cache

theorem ready_valid (cache : KeyCache) (req : ReqB) (S : RdMachine.SnapF) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (D : StoreRd) (hr : S.rd = .ok D) : (ready cache req S).Valid D.reads := by
  unfold ready
  rw [hr]
  cases req with
  | other _ => exact hc D hr
  | agent cmd _ =>
    cases cmd <;> first | exact hc D hr | exact PublicationIndex.valid cache D.reads (hc D hr)

def prepared (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  plan tab (ready cache req S) prov rows now req S

theorem prepared_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    prepared tab cache prov rows now req S = MappedRefreshQueries.reference tab cache prov rows now req S := by
  have hv := ready_valid cache req S hc
  rw [prepared, plan_eq _ _ _ _ _ _ _ T h I hv ht]
  unfold MappedRefreshQueries.reference
  rw [AttemptMemo.refresh_eq, AttemptMemo.refresh_eq,
    RefreshRetreat.plan_sound tab _ prov rows now req S T h I hv ht,
    RefreshRetreat.plan_sound tab _ prov rows now req S T h I hc ht]

#print axioms prepared_eq


#print axioms historical_ok
#print axioms run_eq
#print axioms plan_eq
end Mochi.Foot.MappedLand
