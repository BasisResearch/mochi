import Mochi.Foot.TreeQueryFast
import Mochi.Foot.RefreshRetreatPlan
import Mochi.Foot.RefreshLabels
import Mochi.Foot.AttemptMemo
import Mochi.Foot.LandTextCache

namespace Mochi.Foot.MappedRefreshQueries
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

def queries (g : Tree.Op → Tree.Op) (R : Rd) : Rd :=
  TreeReadMap.reader g (TreeQueryReader.known R)

theorem flat_queries (g : Tree.Op → Tree.Op) (R : Rd) (i f : Nat) :
    flatFileRd (queries g R) i f = flatFileRd R i f := by
  unfold flatFileRd readSnap
  cases hm : R.main.contains i <;>
    simp only [queries,TreeReadMap.reader,TreeQueryReader.known,hm,Bool.false_eq_true,
      ite_false,ite_true,TreeReadMap.get_fileKey]
  all_goals rfl

theorem exact_queries (g : Tree.Op → Tree.Op) (R : Rd) (t : TabI)
    (ht : LocalFlatRead.Exact R t) : LocalFlatRead.Exact (queries g R) t := by
  intro f ids hf
  change flatFileRd (queries g R) t.c f = some ids
  rw [flat_queries]
  exact ht f ids hf

theorem retreat_queries (g : Tree.Op → Tree.Op) (R : Rd) (cache : KeyCache) (i : Nat) :
    retreat cache (queries g R) i = retreat cache R i := by
  have hd : ∀ xs n, depChainRd cache (queries g R) n xs = depChainRd cache R n xs := by
    intro xs
    induction xs with
    | nil => intro n; rfl
    | cons c cs ih =>
      intro n
      simp only [depChainRd,ih]
      rfl
  unfold retreat
  simp only [hd]
  rfl

theorem retreatTab_queries (g : Tree.Op → Tree.Op) (R : Rd)
    (wr : Std.HashSet Path) (t : TabI) (i : Nat) :
    retreatTab (queries g R) wr t i = retreatTab R wr t i := by
  have he : retreatEntry (queries g R) wr i = retreatEntry R wr i := by
    funext f ids
    simp only [retreatEntry,flat_queries]
  have hl : ∀ l m, retreatL (queries g R) wr i l m = retreatL R wr i l m := by
    intro l
    induction l with
    | nil => intro m; rfl
    | cons x xs ih =>
      intro m
      simp only [retreatL,he]
      exact ih _
  unfold retreatTab
  rw [hl]

theorem table_exact {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (g : Tree.Op → Tree.Op) (i : Nat) :
    LocalFlatRead.Exact (queries g R) (RefreshRetreat.baseTabOf tab cache (queries g R) i) := by
  unfold RefreshRetreat.baseTabOf
  cases tab with
  | none => exact LocalFlatRead.build_exact _ _
  | some t =>
    dsimp only
    split
    · exact exact_queries g R t (RefreshFlat.exact_of_OK I hR t (ht t rfl))
    · cases hfr : retreat cache (queries g R) i with
      | none => exact LocalFlatRead.build_exact _ _
      | some fr =>
        dsimp only
        split
        · next hlast =>
          rw [retreatTab_queries]
          have hf : retreat cache R i = some fr := by
            simpa only [retreat_queries] using hfr
          have hok : (retreatTab R fr.writes t i).OK st := by
            refine retreatTab_ok I hR (ht t rfl) fr.writes i ?_
            intro p hp
            rw [← eq_of_beq hlast]
            exact retreat_sound hl I hR cache hc i fr hf p hp
          exact exact_queries g R _ (RefreshFlat.exact_of_OK I hR _ hok)
        · exact LocalFlatRead.build_exact _ _

def tables (tab : Option TabI) (cache : KeyCache) (N : Rd) (n h : Nat) : TabI × TabI :=
  let tn := RefreshRetreat.baseTabOf tab cache N n
  (tn,if n == h then tn else RefreshRetreat.baseTabOf tab cache N h)

theorem tables_exact {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (g : Tree.Op → Tree.Op) (n h : Nat) :
    LocalFlatRead.Exact (queries g R) (tables tab cache (queries g R) n h).1 ∧
      LocalFlatRead.Exact (queries g R) (tables tab cache (queries g R) n h).2 := by
  constructor
  · exact table_exact hl I hR tab ht cache hc g n
  · unfold tables
    dsimp only
    split
    · next he =>
      have hn : n = h := eq_of_beq he
      subst h
      exact table_exact hl I hR tab ht cache hc g n
    · exact table_exact hl I hR tab ht cache hc g h

def core (cache : KeyCache) (D : StoreRd) : LocalLandQueries.Prepared :=
  ⟨{D with reads := TreeQueryReader.known D.reads},cache,TreeQueryFast.reader cache D.reads⟩

@[noinline] def prepare (tab : Option TabI) (cache : KeyCache) (D : StoreRd) :
    LocalLandQueries.Prepared :=
  let P := LocalQueryRR.reuse (LocalRRPair.files (core cache D))
  {P with queries := LandTextCache.reader tab P.queries}

theorem prepare_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (tab : Option TabI) (cache : KeyCache) (hc : cache.Valid D.reads) :
    prepare tab cache D = core cache D := by
  have hd : (core cache D).source.Agrees st :=
    ⟨TreeQueryReader.known_agrees hD.reads,hD.objects⟩
  have hk : (core cache D).keys.Valid (core cache D).source.reads := hc
  have hq : (core cache D).queries = reader (TreePastSafe.retain (TreePastIndex.index D.reads))
      (core cache D).source.reads :=
    (TreeQueryFast.reader_eq cache D.reads).trans (TreeQueryReader.reader_eq cache hl I hD.reads hc)
  simp only [prepare,LocalQueryRR.reuse_eq,LocalRRPair.files_eq hl I hd hk _ hq,
    LandTextCache.reader_eq]

#print axioms table_exact
#print axioms tables_exact
#print axioms prepare_eq

def guarded (req : ReqB) (rd : Except String StoreRd) (p : Plan) : Plan :=
  ResolveSidesRd.addB req rd (ResolveSeen.reads req rd (ResolveAtomic.guardB req p))

/-- The old complete bounded-refresh computation. -/
def reference (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  AttemptMemo.refresh req S fun U => guarded req U.rd (RefreshRetreat.plan tab cache prov rows now req U)

/-- Keep the published and linear-chain cases. On forks, check file labels
before asking for the full graph at the requested version. -/
def indexed (t : TabI) (cache : KeyCache) (R N : Rd) (i : Nat) : TabI :=
  if t.c == i then t else
  match retreat cache N i with
  | some fr => if fr.last == t.c then retreatTab N fr.writes t i else RefreshLabels.build cache R N t i
  | none => RefreshLabels.build cache R N t i

theorem indexed_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op)
    (t : TabI) (ht : LocalFlatRead.Exact (reader g R) t) (i : Nat) :
    indexed t cache R (reader g R) i =
      RefreshRetreat.baseTabOf (some t) cache (reader g R) i := by
  simp only [indexed,RefreshRetreat.baseTabOf,RefreshLabels.build_eq hl I hr cache hc g t ht]
  rfl

def selectTables (tab : Option TabI) (cache : KeyCache) (R N : Rd) (n h : Nat) : TabI × TabI :=
  match tab with
  | none => RefreshFrontier.pair cache R N n h
  | some t =>
    let tn := indexed t cache R N n
    (tn,if n == h then tn else indexed t cache R N h)

/-- Keep the exact source separately from the past-safe query reader. -/
@[noinline] def run (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (ws : String) (json : Bool)
    (inp : InputB) (S : RdMachine.SnapF) (D : StoreRd) : Plan :=
  let P := prepare tab cache D
  let C := {S with rd := .ok P.source}
  let Q := {P.source with reads := P.queries}
  let req := ReqB.agent (.refresh ws json) inp
  guarded req (.ok Q)
    (RefreshFrontier.refresh (selectTables tab cache P.source.reads P.queries) cache P.queries prov rows now ws json inp C P.source)

theorem run_loaded (tab cache prov rows now ws json inp S T D st)
    (h : RdMachine.RelF2 S T) (I : InvSnap T) (hs : T.st = .ok st)
    (hl : FState.loadB T.bytes T.l = .ok st) (hD : D.Agrees st)
    (hc : cache.Valid D.reads) (ht : TabIFor st tab) :
    run tab cache prov rows now ws json inp S D =
      loadedPlan prov rows now (.agent (.refresh ws json) inp) T st := by
  let J := I st hs
  let E : StoreRd := {D with reads := TreeQueryReader.known D.reads}
  let g := TreePastSafe.retain (TreePastIndex.index D.reads)
  let C : RdMachine.SnapF := {S with rd := .ok E}
  let req := ReqB.agent (.refresh ws json) inp
  have hE : E.Agrees st := ⟨TreeQueryReader.known_agrees hD.reads,hD.objects⟩
  have H := TreeQueryReader.known_safe J hD.reads
  have B := TreePastIndex.bound J hD.reads
  have hq : TreeQueryReader.reader cache D.reads = reader g E.reads :=
    TreeQueryReader.reader_eq cache hl J hD.reads hc
  have hC : RdMachine.RelF2 C T := by
    refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
    change StoreReadsFor (.ok E) T.st
    rw [hs]
    exact hE
  have hk : ∀ A, C.rd = .ok A → cache.Valid A.reads := by
    intro A he
    change Except.ok E = Except.ok A at he
    cases he
    exact hc
  have hn : ∀ s, T.st = .ok s → TabIFor s none := fun s _ => tabIFor_none s
  have hx : ∀ n t, LocalFlatRead.Exact (reader g E.reads) (selectTables tab cache E.reads (reader g E.reads) n t).1 ∧
      LocalFlatRead.Exact (reader g E.reads) (selectTables tab cache E.reads (reader g E.reads) n t).2 := by
    intro n t
    cases tab with
    | none => exact RefreshFrontier.pair_exact hl J hE.reads cache hc g n t
    | some u =>
      have hu := exact_queries g D.reads u (RefreshFlat.exact_of_OK J hD.reads u (ht u rfl))
      simp only [selectTables,indexed_eq hl J hE.reads cache hc g u hu]
      exact tables_exact hl J hD.reads (some u) ht cache hc g n t
  unfold run
  rw [prepare_eq hl J hD tab cache hc, core, TreeQueryFast.reader_eq]
  change guarded req (.ok {E with reads := TreeQueryReader.reader cache D.reads})
    (RefreshFrontier.refresh (selectTables tab cache E.reads (TreeQueryReader.reader cache D.reads))
      cache (TreeQueryReader.reader cache D.reads) prov rows now ws json inp C E) = _
  rw [hq,RefreshFrontier.refresh_eq hl J hE cache hc _ H B _ hx prov rows now ws json inp C rfl]
  rw [LocalRefreshResolveStream.inner_eq cache prov rows now req C T hC I hk,
    LocalLand.inner_eq none cache prov rows now req C T hC I hk hn,
    UFlatRetry.plan_sound none cache prov rows now req C T hC I hk hn]
  unfold guarded
  rw [TreeQueryRefresh.addSides g E (TreePastSafe.valid H),TreeQueryRefresh.seen]
  rw [addB_reads_eq hE J,ResolveSeen.reads_eq_loaded hE]
  rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req,S.rd with
  | .agent (.refresh ws json) inp,.ok D => run tab cache prov rows now ws json inp S D
  | _,_ => reference tab cache prov rows now req S

/-- Equality of the entire previous computation, including all guards, actions
and batches, without claiming reader equality for the shortened tree records. -/
theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = reference tab cache prov rows now req S := by
  unfold plan
  cases hr : S.rd with
  | error e =>
    cases req with
    | other q => rfl
    | agent cmd inp => cases cmd <;> rfl
  | ok D =>
    cases req with
    | other q => rfl
    | agent cmd inp =>
      cases cmd <;> try rfl
      case refresh ws json =>
        change run tab cache prov rows now ws json inp S D = reference tab cache prov rows now _ S
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          rw [run_loaded tab cache prov rows now ws json inp S T D st h I hs
            (h.2.2.2.2 st hs) hd (hc D hr) (ht st hs)]
          symm
          unfold reference
          rw [AttemptMemo.refresh_eq]
          unfold guarded
          rw [RefreshRetreat.plan_sound tab cache prov rows now _ S T h I hc ht,hr,
            addB_reads_eq hd (I st hs),ResolveSeen.reads_eq_loaded hd]
          rfl

#print axioms flat_queries
#print axioms retreat_queries
#print axioms retreatTab_queries
#print axioms run_loaded
#print axioms plan_eq

end Mochi.Foot.MappedRefreshQueries
