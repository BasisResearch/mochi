import Mochi.Foot.TipRead
import Mochi.Foot.LandAdmission
import Mochi.Foot.StatusBasisRd
import Mochi.Foot.PrepareResolve
import Mochi.Foot.FlatDelta
import Mochi.Foot.UFlatRetry
import Mochi.Impl.Fast.DocHealth
import Mochi.Publication
import Mochi.Foot.RequiredMerge
import Mochi.Foot.AfterLookup

/-! The commit lane checks the batch it is about to give the WAL.
The submitting client has no role in supplying a successful check. -/
namespace Mochi.Remote.Publication
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
open Mochi.Publication

/-- Which workspace needs composition is shared by local and remote shells. -/
def refreshBase (base : Bytes) (tip : ChangeId) : Option ChangeId :=
  match Base.parse base with
  | some (.change n) => if n = tip then none else some n
  | _ => none

theorem refreshBase_iff (base : Bytes) (tip n : ChangeId) :
    refreshBase base tip = some n ↔ Base.parse base = some (.change n) ∧ n ≠ tip := by
  unfold refreshBase
  cases Base.parse base with
  | none => simp
  | some b =>
    cases b with
    | head => simp
    | change k => by_cases h : k = tip <;> simp [h] <;> grind

def attach (files : WorkspaceB) (modes : List (Path × Tree.Kind)) : Image :=
  let index := firstMap modes
  files.map fun (p,b) => (p,index[p]?.getD .file,b)

/-- Read the checkout without lenient conflict fallbacks. A mode must also be decided. -/
def image (tops : List Tree.Op) (files : Option WorkspaceB) : Option Image := do
  let fs ← files
  let t ← TreeK.flatten ⟨tops⟩
  let groups := TreeK.groups tops
  let modes ← (liveFiles tops t).mapM fun (i,p) => do
    let k ← ModeIndex.lookup groups i
    pure (p,k)
  pure (attach fs modes)

def observe (R : Rd) : Option Root := do
  let tip :: rest := frontierRd R | none
  let im ← image (R.head treePath).treeOps.toList (viewFilesRd R R.head)
  pure ⟨tip, im, rest⟩

def intent (a : Root) (i : InputB) : Option Intent := do
  let some (.change n) := Base.parse i.base.toList | none
  let modes := i.modes.getD (a.image.map fun (p,k,_) => (p,k))
  pure ⟨n,attach (mkWorkspaceB i.files) modes⟩

/-- Use exactly the numbered reader, including at a mode companion's parent. -/
def numbered (R : Rd) (n : ChangeId) : Option Image :=
  image (R.snap n treePath).treeOps.toList (viewFilesRd R (R.snap n))

theorem numbered_eq {R : Rd} {s : FState} (h : R.Agrees s)
    {n : ChangeId} (hn : n ∈ s.main.toList) :
    numbered R n = image ((s.changeView n).get treePath).treeOps.toList
      (viewFilesB (s.changeView n)) := by
  have eq : R.snap n = (s.changeView n).get := funext (h.snap n hn)
  rw [numbered, eq, viewFilesRd_eq h (s.changeView n) rfl rfl]

def observed (s : FState) : Option Root := do
  let tip :: rest := s.frontier | none
  let im ← image (s.headView.get treePath).treeOps.toList (viewFilesB s.headView)
  pure ⟨tip, im, rest⟩

theorem observe_eq {R : Rd} {s : FState} (h : R.Agrees s) :
    observe R = observed s := by
  have hh : R.head = s.headView.get := funext h.head
  simp only [observe, observed, frontierRd_eq h, hh, viewFilesRd_eq h s.headView rfl rfl]

/-- Reuse exactly one generation's materialized files across preflight and
replay. A file hits only for the identical ordered vector of text IDs.
The writer validates that no submit can overwrite a cached text. -/
structure Rendered where
  bound : Nat := 0
  files : Thunk (Std.HashMap Nat (List Nat × Thunk (Option ByteArray))) := Thunk.mk fun _ => {}

def renderIds (R : Rd) (ids : List Nat) : Option ByteArray :=
  (linesFromIds R ids).map fun ls => joinBA (ls.map Prod.snd)

def Rendered.Valid (m : Rendered) (R : Rd) : Prop :=
  ∀ (f : Nat) (ids : List Nat) (v : Thunk (Option ByteArray)), m.files.get[f]? = some (ids,v) → (∀ i ∈ ids, i < m.bound) →
    v.get = renderIds R ids

def renderIndex (state : Except String StoreRd) (flat : Option TabI) : Rendered :=
  match state,flat with
  | .ok D,some t => ⟨D.reads.nextId, Thunk.mk fun _ =>
      t.m.map fun _ ids => (ids, Thunk.mk fun _ => renderIds D.reads ids)⟩
  | _,_ => {}

theorem renderIndex_valid (D : StoreRd) (flat : Option TabI) :
    (renderIndex (.ok D) flat).Valid D.reads := by
  intro f ids v h _
  cases flat with
  | none => simp [renderIndex,Thunk.get] at h
  | some t =>
    simp only [renderIndex,Thunk.get,Std.HashMap.getElem?_map] at h
    obtain ⟨x,_,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    rfl

def Rendered.read (m : Rendered) (R : Rd) (f : Nat) (ids : List Nat) : Option ByteArray :=
  match m.files.get[f]? with
  | some (old,v) =>
    if old = ids ∧ (∀ i ∈ ids, i < m.bound) then v.get else renderIds R ids
  | none => renderIds R ids

theorem Rendered.read_eq {m : Rendered} {R} (h : m.Valid R) (f ids) :
    m.read R f ids = renderIds R ids := by
  unfold read
  split
  · next old v e =>
    split
    · next yes => exact h f ids v (yes.1 ▸ e) yes.2
    · rfl
  · rfl

private theorem Rendered.Valid.stable {m : Rendered} {R T : Rd} (h : m.Valid R)
    (same : ∀ i, i < m.bound → T.text i = R.text i) : m.Valid T := by
  intro f ids v hv lt
  rw [h f ids v hv lt]
  unfold renderIds linesFromIds
  congr 1
  apply mapM_congr_mem
  intro i hi
  rw [same i (lt i hi)]

/-- The daemon already pins the line table and packed parent IDs. No store
object is decoded just to rediscover the parents of a historical change. -/
structure Index where
  flat : Option TabI := none
  cells : PackedKeys.Cells := {}
  rendered : Rendered := {}

def Index.Valid (ix : Index) (R : Rd) (s : FState) : Prop :=
  TabIFor s ix.flat ∧ (PackedKeys.cache ix.cells).Valid R ∧ ix.rendered.Valid R

theorem empty_valid (R : Rd) (s : FState) : Index.Valid {} R s := by
  constructor
  · intro t h; cases h
  · constructor
    · intro c m h; simp [PackedKeys.cache] at h
    · intro f ids v h; simp [Thunk.get] at h

def pinned (ix : Index) (R : Rd) : Bool :=
  RequiredMerge.pinnedAt R (LandAdmission.frontier ix.cells R)

theorem pinned_eq {ix : Index} {R s} (h : ix.Valid R s) :
    pinned ix R = RequiredMerge.pinned R := by
  rw [pinned,LandAdmission.frontier_eq _ _ h.2.1]; rfl

def atHead (ix : Index) (R : Rd) (n : Nat) : Option WorkspaceB :=
  let tops := (R.head treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_,p) => !p.contains ".mochi"
    (fs.mapM fun (x : Nat × Path) =>
      let cached := ix.flat.bind fun tab => if tab.c = n then tab.m[x.1]? else none
      let bytes := match cached with
        | some ids => ix.rendered.read R x.1 ids
        | none => (fileLinesARd R (R.head (fileKey x.1))).map fun (ls : List (Nat × ByteArray)) => joinBA (ls.map Prod.snd)
      bytes.map fun b => (x.2,b)).map mkWorkspaceB

theorem atHead_eq {ix : Index} {R : Rd} {s : FState} (ag : R.Agrees s) (I : s.Inv)
    (ht : ix.Valid R s) {n} (hn : R.headIs = some n) :
    atHead ix R n = viewFilesRd R R.head := by
  have get : R.head = readSnap R n := by
    funext p
    rw [ag.head p,(I.headIs n (ag.headIs.symm.trans hn)).2 p,readSnap_eq ag I n p]
  unfold atHead viewFilesRd
  dsimp only
  cases hf : TreeK.flatten ⟨(R.head treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    congr 1
    apply mapM_congr_mem
    intro ⟨f,p⟩ _
    dsimp only
    split
    · next ids hit =>
      obtain ⟨tab,h,e⟩ := Option.bind_eq_some_iff.mp hit
      split at e
      · next he =>
        have exactIds := ht.1 tab h f ids e
        rw [Rendered.read_eq ht.2.2,renderIds,linesFromIds_eq ag I (he ▸ exactIds : flatOf s n f = some ids),← get]
        simp only [Option.map_map]; rfl
      · contradiction
    · simp only [Option.map_map]; rfl

/-- Reuse the generation's certified line IDs. Only a known head can
use a numbered basis. A conflicted or unindexed view keeps the strict reader. -/
def indexed (ix : Index) (R : Rd) : Option Root := do
  let tip :: rest := LandAdmission.frontier ix.cells R | none
  let files := match R.headIs with
    | none => viewFilesRd R R.head
    | some n => atHead ix R n
  let im ← image (R.head treePath).treeOps.toList files
  pure ⟨tip,im,rest⟩

theorem indexed_eq {R : Rd} {s : FState} (ag : R.Agrees s) (I : s.Inv)
    {ix : Index} (ht : ix.Valid R s) : indexed ix R = observe R := by
  unfold indexed
  rw [LandAdmission.frontier_eq _ _ ht.2.1]
  cases hn : R.headIs with
  | none => rfl
  | some n =>
    simp only [atHead_eq ag I ht hn,observe]

private theorem sameHead {R : Rd} {s : FState} (ag : R.Agrees s) (I : s.Inv)
    {n : ChangeId} (h : R.headIs = some n) : R.snap n = R.head := by
  obtain ⟨mem,eq⟩ := I.headIs n (ag.headIs.symm.trans h)
  funext p
  rw [ag.snap n mem,ag.head p]
  exact (eq p).symm

private theorem passed {p : Prop} [Decidable p] {u : Unit}
    (h : guard (f := Option) p = some u) : p := by
  by_cases hn : p
  · exact hn
  · simp [guard,hn] at h

/-- Validate the actual object referenced by a submit, with the allocation
bounds and dependencies of the state immediately before that record. -/
def ready (bound : Nat) (g : Cli.Hash → Option ByteArray) (R : Rd2) : Record Cli.Hash → Bool
  | .land _ => true
  | .submit k =>
    match (g k).bind (decB cobjB) with
    | none => false
    | some o => decide (o.id = R.nextChange) &&
        freshDocIds (max bound R.nextId) (o.texts.map Prod.fst) {} &&
        (freshDocIds R.nextId (o.edits.map CEdit.id) {} &&
          o.deps.all R.storeOrder.contains)

private theorem ready_sound {bound : Nat} {g : Cli.Hash → Option ByteArray} {R s r t} (ag : Rd2.Agrees R s)
    (hg : ∀ k, g k = s.objs.get k) (valid : DocReach s)
    (ok : ready bound g R r = true) (step : s.replay r = .ok t) : DocReach t := by
  cases r with
  | submit k =>
    simp only [FState.replay, ← getObjB_eq, getObjB] at step
    simp only [ready, hg k] at ok
    cases ho : (s.objs.get k).bind (decB cobjB) with
    | none => simp [ho] at ok
    | some o =>
      rw [ho] at step ok
      have order : R.storeOrder = s.storeOrder := ag.toAgrees.storeOrder
      have next : R.nextId = s.nextId := ag.toAgrees.nextId
      have docs : docSubmitOK s o = true := by
        simp only [Bool.and_eq_true,next,order,List.all_eq_true] at ok
        rw [docSubmitOK,Bool.and_eq_true,List.all_eq_true]
        exact ⟨ok.2.1, fun d hd => (valid.1.ordMem d).1 (by simpa using ok.2.2 d hd)⟩
      dsimp only at step
      split at step
      next _ u hu =>
        cases step
        exact (valid.submit docs hu).with_ol u.objs _
      · cases step
  | land c =>
    simp only [FState.replay] at step
    split at step
    next _ u hu =>
      cases step
      exact (valid.land hu).with_ol u.objs _
    · cases step

private theorem rendered_step {m : Rendered} {R T : Rd2} {g r}
    (h : m.Valid R.toRd) (ok : ready m.bound g R r = true)
    (step : rafterStep g R r = .ok T) : m.Valid T.toRd := by
  apply h.stable
  intro i lt
  cases r with
  | land c =>
    simp only [rafterStep,rland] at step
    split at step <;> simp_all only [throw,reduceCtorEq]
    split at step
    · contradiction
    split at step
    · contradiction
    cases step
    rfl
  | submit k =>
    simp only [rafterStep,rsubmit] at step
    cases ho : (g k).bind (decB cobjB) with
    | none => rw [ho] at step; contradiction
    | some o =>
      simp only [ho] at step
      split at step
      · contradiction
      cases step
      simp only [ready,ho,Bool.and_eq_true] at ok
      have fresh := ((freshDocIds_eq _ _ _).mp ok.1.2).1
      have miss : o.texts.lookup i = none := by
        apply SnapList.lookup_none
        intro p hp eq
        have ge := (fresh p.1 (List.mem_map_of_mem hp)).1
        omega
      simp only [Rd2.submitted,miss]

/-- A prefix may expose only the original frontier or the complete result,
including modes. A new number must also name that exact result. -/
def acceptsView (old : List ChangeId) (a z : Root) (ix : Index) (R : Rd) : Bool :=
  pinned ix R &&
    (decide (R.main.toList = old ∧ indexed ix R = some a) ||
     decide (R.main.toList = old ++ [z.tip] ∧
       indexed {ix with flat := some (buildFlatDelta PrepareResolve.empty R ix.flat z.tip)} R = some z ∧
       (R.headIs = some z.tip ∨ numbered R z.tip = some z.image)))

def Justified (old : List ChangeId) (a z : Root) (s : FState) : Prop :=
  RequiredMerge.pinnedState s = true ∧
    ((s.main.toList = old ∧ observed s = some a) ∨
     (s.main.toList = old ++ [z.tip] ∧ observed s = some z ∧
      image ((s.changeView z.tip).get treePath).treeOps.toList
        (viewFilesB (s.changeView z.tip)) = some z.image))

theorem view_sound {R s old a z} {ix : Index} (ag : Rd.Agrees R s) (I : s.Inv)
    {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok s) (ht : ix.Valid R s)
    (h : acceptsView old a z ix R = true) : Justified old a z s := by
  -- The appended reader already represents the new tip. Replaying the
  -- historical tree to rebuild this table would decode the entire store.
  have fresh : Index.Valid {ix with flat := some (buildFlatDelta PrepareResolve.empty R ix.flat z.tip)} R s := by
    refine ⟨?_,ht.2⟩
    intro t eq
    cases eq
    rw [buildFlatDelta_eq hl I ag _ (PrepareResolve.empty_valid R) ix.flat ht.1,buildFlatTab_eq I ag]
    exact TabI.build_ok s z.tip
  simp only [acceptsView,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    ag.main,pinned_eq ht,indexed_eq ag I ht,indexed_eq ag I fresh,RequiredMerge.pinned_eq ag I] at h
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨same,before⟩ | ⟨add,obs,read⟩
  · exact .inl ⟨same,(observe_eq ag).symm.trans before⟩
  · have mem : z.tip ∈ s.main.toList := by rw [add]; simp
    refine .inr ⟨add,(observe_eq ag).symm.trans obs, (numbered_eq ag mem).symm.trans ?_⟩
    rcases read with head | seen
    · rw [numbered,sameHead ag I head]
      unfold observe at obs
      cases hf : frontierRd R <;> rw [hf] at obs
      case nil => contradiction
      case cons n ns =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at obs
        obtain ⟨im,he,rfl⟩ := obs
        exact he
    · exact seen

/-- One fold. Each tail uses the reads produced by the preceding record. -/
def walk (m : Rendered) (g : Cli.Hash → Option ByteArray) (safe : Rd → Bool) :
    Rd2 → List (Record Cli.Hash) → Option Rd2
  | R, [] => some R
  | R, r :: rs => do
    guard (ready m.bound g R r)
    let T ← (AfterLookup.step g R r).toOption
    guard (safe T.toRd)
    walk m g safe T rs

theorem walk_sound {g : Cli.Hash → Option ByteArray} {safe : Rd → Bool} (rs : List (Record Cli.Hash)) {R Z : Rd2} {s : FState}
    (hg : ∀ k, g k = FObjs.get s.objs k) (initial : safe R.toRd = true) (ag : AfterInv R s) (valid : DocReach s)
    {m : Rendered} (mem : m.Valid R.toRd) (ok : walk m g safe R rs = some Z) (p : Nat) :
    ∃ t T, (rs.take p).foldlM FState.replay s = .ok t ∧ DocReach t ∧
      AfterInv T t ∧ safe T.toRd = true ∧ m.Valid T.toRd ∧
      (rs.length ≤ p → Z = T) := by
  induction rs generalizing R s p with
  | nil =>
    simp only [walk,Option.some.injEq] at ok
    exact ⟨s,R,by simp; rfl,valid,ag,initial,mem,fun _ => ok.symm⟩
  | cons r rs ih =>
    rw [walk,AfterLookup.step_eq] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hr,T,hT,_,hgood,hrest⟩ := ok
    have rel := rafterStep_inv hg ag r
    cases e : rafterStep g R r with
    | error _ => simp [e,Except.toOption] at hT
    | ok U =>
      simp only [e,Except.toOption,Option.some.injEq] at hT
      subst U
      rw [e] at rel
      cases hs : s.replay r with
      | error _ => rw [hs] at rel; exact rel.elim
      | ok u =>
        rw [hs] at rel
        have hu : AfterInv T u := rel
        have vu := ready_sound ag.agrees hg valid (passed hr) hs
        cases p with
        | zero => exact ⟨s,R,rfl,valid,ag,initial,mem,by simp⟩
        | succ p =>
          obtain ⟨t,V,load,v,agree,good,cache,done⟩ :=
            ih (fun k => by rw [replay_objs' hs]; exact hg k) (passed hgood) hu vu (rendered_step mem (passed hr) e) hrest p
          refine ⟨t,V,?_,v,agree,good,cache,fun h => done (by simpa using h)⟩
          · simp only [List.take_succ_cons,List.foldlM_cons,hs,bind,Except.bind]; exact load

/-- These are exactly the two append lengths the WAL may recover, given
that a nonempty record prefix requires the entire object batch. -/
def Cut (b : Crash.Batch) (xs ys : List Bytes) : Prop :=
  ∃ q p, xs = b.objs.take q ∧ ys = b.recs.take p ∧ (0 < p → q = b.objs.length)

def audit (D : StoreRd) (a z : Root) (b : Crash.Batch) (ix : Index) : Option Rd2 := do
  let g ← putsF D.objects b.objs
  let rs ← b.recs.mapM (Record.codec Codec.bytes).decode
  let R := Rd2.ofRd (tipRead D.reads)
  walk ix.rendered g (acceptsView D.reads.main.toList a z {ix with flat := UFlatRetry.kept ix.flat D.reads})
    {R with hasObj := fun k => (g k).isSome} rs

private theorem decoded_take {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (n : Nat) :
    (xs.take n).mapM f = some (ys.take n) ∧ ys.length = xs.length := by
  induction xs generalizing ys n with
  | nil => simp at h; subst ys; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    cases n with
    | zero => simp [(ih hz 0).2]
    | succ n =>
      obtain ⟨ht,hl⟩ := ih hz n
      simp [List.mapM_cons,hy,ht,hl]

private theorem put_take {xs : List Bytes} {s t : FObjs} (h : putAll xs s = some t) (q : Nat) :
    ∃ u, putAll (xs.take q) s = some u := by
  unfold putAll at *
  rw [← List.take_append_drop q xs,List.foldlM_append] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  exact ⟨_,h.choose_spec.1⟩

/-- Every WAL recovery cut reopens a valid store with a checked observation.
The full cut yields precisely the reads used for the commit decision. -/
theorem audit_sound {D : StoreRd} {a z b Z} {s : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok s) (valid : DocReach s) (hD : D.Agrees s)
    (pin : RequiredMerge.pinned D.reads = true)
    {ix : Index} (ht : ix.Valid D.reads s)
    (ha : observe D.reads = some a) (ok : audit D a z b ix = some Z)
    {xs ys} (cut : Cut b xs ys) :
    ∃ t, s.extend xs ys = .ok t ∧ DocReach t ∧ Justified s.main.toList a z t ∧
      (xs = b.objs → ys = b.recs → Z.toRd.Agrees t) := by
  simp only [audit,tipRead_eq valid.1 hD.reads,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,hg,rs,hr,walked⟩ := ok
  have put := putsF_eq b.objs D.objects s.objs hD.objects
  rw [hg] at put
  cases hp : b.objs.foldlM (fun s b => (FObjs.put b s).map (·.2)) s.objs with
  | none => rw [hp] at put; exact put.elim
  | some os =>
    rw [hp] at put
    let R := Rd2.ofRd D.reads
    let T := {R with hasObj := fun k => (g k).isSome}
    let u := {s with objs := os}
    have pre : AfterInv R s := afterInv_of_load hl valid.1
      (ofRd_agrees valid.1 (load_tidsDom (by rw [← loadB_eq]; exact hl)) hD.reads)
    have start : AfterInv T u := by
      refine ⟨{pre.agrees with hasObj := fun k => ?_},pre.tidsDom,pre.ordMem,pre.mainSet,pre.envIds⟩
      show (g k).isSome = (os.objs.lookup k).isSome
      rw [lookup_inst k os.objs]
      exact congrArg Option.isSome (put k)
    have old : observed s = some a := (observe_eq hD.reads).symm.trans ha
    have marker := (RequiredMerge.pinned_eq hD.reads valid.1).symm.trans pin
    let saved := {ix with flat := UFlatRetry.kept ix.flat D.reads}
    have hv : TabIFor s saved.flat := UFlatRetry.kept_ok ix.flat ht.1
    have init : acceptsView D.reads.main.toList a z saved T.toRd = true := by
      have eq : observe T.toRd = some a := (observe_eq start.agrees.toAgrees).trans old
      have same : T.toRd.main = D.reads.main := rfl
      unfold acceptsView
      have marked : RequiredMerge.pinned T.toRd = true :=
        (RequiredMerge.pinned_eq start.agrees.toAgrees (valid.with_ol os s.log).1).trans marker
      have kept : saved.Valid T.toRd u := ⟨hv, ht.2⟩
      rw [same,pinned_eq kept,indexed_eq start.agrees.toAgrees (valid.with_ol os s.log).1 kept,eq,marked]
      simp
    obtain ⟨q,p,rfl,rfl,all⟩ := cut
    by_cases filled : b.objs.take q = b.objs
    · rw [filled]
      obtain ⟨taken,len⟩ := decoded_take hr p
      obtain ⟨t,V,load,reach,ag,good,cache,done⟩ := walk_sound rs (s := u) (g := g)
        (fun k => put k) init start (valid.with_ol os s.log) (ht.2.2.stable (fun _ _ => rfl)) walked p
      have ext : s.extend b.objs (b.recs.take p) = .ok t := by
        simp only [FState.extend,hp,taken]; exact load
      have loadT : FState.loadB (ob.toList ++ frames b.objs).toByteArray
          (lb.toList ++ frames (b.recs.take p)).toByteArray = .ok t := by
        rw [loadB_eq] at hl
        simp only [loadB_eq, BA.toList_toByteArray]
        exact (load_append hl _ _).trans ext
      have kept := flatPrefix_extend hv (UFlatRetry.kept_main ix.flat hD.reads) valid.1 reach.1 ext
      rw [hD.reads.main] at good
      refine ⟨t,ext,reach,view_sound ag.agrees.toAgrees reach.1 loadT ⟨kept, KeyCache.valid_extend ht.2.1 hD.reads ag.agrees.toAgrees ext,cache⟩ good,?_⟩
      · intro _ same
        have le : rs.length ≤ p := by
          rw [len,← same]
          exact List.length_take_le _ _
        rw [done le]
        exact ag.agrees.toAgrees
    · have zero : p = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        exact filled (by rw [all h,List.take_length])
      subst p
      obtain ⟨v,hv⟩ := put_take (xs := b.objs) (s := s.objs) hp q
      unfold putAll at hv
      refine ⟨{s with objs := v},?_,valid.with_ol v s.log,?_,?_⟩
      · simp only [FState.extend,hv,List.take_zero,List.mapM_nil]; rfl
      · exact ⟨marker,.inl ⟨rfl,old⟩⟩
      · exact fun same => (filled same).elim

#print axioms audit_sound
inductive Writer where
  | edit (input : InputB)
  | join (evidence : ByteArray)
  | unknown

def agentWriter (c : ACmd) (i : InputB) : Writer :=
  match c with
  | .land .. | .resolve .. => .edit i
  | _ => if RequiredMerge.publisher c then .join i.wsFacts else .unknown

def writer : ReqB → Writer
  | .agent c i => agentWriter c i
  | .other (.agent c i) => agentWriter c {
      base := i.base.toByteArray, files := i.files.map fun (p,b) => (p,b.toByteArray),
      modes := i.modes, wsFacts := i.wsFacts.toByteArray }
  | _ => .unknown

def direct : Cmd → ByteArray → Writer
  | .mergeHeads .., ev => .join ev
  | _, _ => .unknown

/-- Only this choice depends on the policy for numbered work off main.
A join can publish the existing conflict-free union, never client files. -/
def target (a : Root) : Writer → Option Intent
  | .unknown => none
  | .edit i => do
    guard a.rest.isEmpty
    intent a i
  | .join ev => do
    unless a.rest.isEmpty do
      guard (RequiredMerge.receiptHeads ev = some (a.tip :: a.rest))
    pure ⟨a.tip,a.image⟩

structure Proposal where
  before : Root
  request : Intent
  parents : List Image

def parentsOf (R : Rd) (a : Root) : Option (List Image) :=
  if a.rest.isEmpty then some [] else (a.tip :: a.rest).mapM (numbered R)

private theorem parents_mem {R a ps} (h : parentsOf R a = some ps)
    {im} (mem : im ∈ (a.tip :: a.rest).filterMap (numbered R)) (multi : a.rest ≠ []) :
    im ∈ ps := by
  unfold parentsOf at h
  rw [ite_eq_right (by simp [multi])] at h
  generalize a.tip :: a.rest = ns at h mem
  induction ns generalizing ps with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨v,hv,vs,hvs,rfl⟩ := h
    simp only [List.filterMap_cons,hv,List.mem_cons] at mem
    exact mem.elim (fun e => e.symm ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (ih hvs m))

def propose (D : StoreRd) (w : Writer) (ix : Index := {}) : Option Proposal := do
  let a ← indexed ix D.reads
  let q ← target a w
  guard (q.base = a.tip)
  let parents ← parentsOf D.reads a
  pure ⟨a,q,parents⟩

/-- Exactly one addressed edit of the complete frontier. -/
def spine (parents : List ChangeId) (b : Crash.Batch) : Option ChangeId := do
  let [bytes] := b.objs | none
  let o ← cobjC.decode bytes
  guard (o.deps = parents)
  guard (b.recs = writeRecordsList bytes o.id)
  pure o.id
where
  writeRecordsList (bytes : Bytes) (n : ChangeId) :=
    [(Record.codec Codec.bytes).enc (.submit (objHash bytes)),
     (Record.codec Codec.bytes).enc (.land n)]

structure Candidate extends Proposal where
  result : Root

def prepare (D : StoreRd) (w : Writer) (b : Crash.Batch) (ix : Index := {}) : Option Candidate := do
  let p ← propose D w ix
  let tip ← spine (p.before.tip :: p.before.rest) b
  let z : Root := ⟨tip,p.request.wanted,[]⟩
  guard (z.image.any fun x => x.1 == ["spec","pinned"])
  let E ← audit D p.before z b ix
  guard (E.main.toList = D.reads.main.toList ++ [tip])
  pure ⟨p,z⟩

structure Receipt where
  key : Nat × Nat
  before : Root
  wanted : Image
  parents : List Image

def Proposal.inputs (p : Proposal) := p.before.image :: p.parents

def matchesReceipt (key : Nat × Nat) (p : Proposal) (r : Option Receipt) : Bool :=
  match r with
  | none => false
  | some x => decide (key = x.key ∧ p.before = x.before ∧ p.request.wanted = x.wanted ∧
      p.parents = x.parents)

def authorize (key : Nat × Nat) (p : Proposal) (r : Option Receipt) : Bool :=
  (p.inputs.all fun im => decide (source im = source p.request.wanted)) || matchesReceipt key p r

/-- The single commit boundary. The caller supplies the actual replanned
batch, the live reader and private evidence from outside the writer. -/
def decision (w : Writer) (state : Except String StoreRd) (b : Crash.Batch)
    (key : Nat × Nat) (receipt : Option Receipt) (ix : Index := {}) : Option Resp :=
  match state with
  | .error _ => some (.fail "refused: unreadable main. Nothing written.\n")
  | .ok D =>
    if pinned ix D.reads then
      match prepare D w b ix with
      | none => some (.fail "refused: proposal does not extend the checked frontier. Refresh and retry. Nothing written.\n")
      | some c => if authorize key c.toProposal receipt then none else
          some (.fail "refused: no passing statement check for this exact proposal. Nothing written.\n")
    else none

def Trusted (check : Image → Image → Prop) (receipt : Option Receipt) : Prop :=
  ∀ x, receipt = some x → ∀ im ∈ x.before.image :: x.parents, check (source im) (source x.wanted)

private theorem receipt_sound {key p receipt check} (trusted : Trusted check receipt)
    (refl : ∀ x, check x x) (ok : authorize key p receipt = true) :
    ∀ im ∈ p.inputs, check (source im) (source p.request.wanted) := by
  intro im hm
  rcases Bool.or_eq_true_iff.mp ok with eq | hit
  · rw [of_decide_eq_true ((List.all_eq_true.mp eq) im hm)]
    exact refl _
  cases receipt with
  | none => contradiction
  | some x =>
    obtain ⟨_,hb,hw,hp⟩ := of_decide_eq_true hit
    rw [hw]
    apply trusted x rfl
    rw [← hb,← hp]
    exact hm

def Reopens (o l : Bytes) (s : FState) (a z : Root) (b : Crash.Batch) : Prop :=
  ∀ xs ys, Cut b xs ys →
    ∃ t, FState.load (o ++ frames xs) (l ++ frames ys) = .ok t ∧
      DocReach t ∧ Justified s.main.toList a z t ∧
      (xs = b.objs → ys = b.recs → observed t = some z)

theorem refines {D : StoreRd} {s : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok s) (valid : DocReach s) (hD : D.Agrees s)
    {w : Writer} (protectedRoot : RequiredMerge.pinned D.reads = true)
    {b : Crash.Batch} {check : Image → Image → Prop} (refl : ∀ x, check x x)
    {key receipt} (trusted : Trusted check receipt)
    {ix : Index} (admitted : decision w (.ok D) b key receipt ix = none)
    (htab : ix.Valid D.reads s) :
    ∃ a q z, observed s = some a ∧ target a w = some q ∧
      spine (a.tip :: a.rest) b = some z.tip ∧
      Mochi.Publication.Step check a q z ∧ Reopens ob.toList lb.toList s a z b ∧
      (∀ im ∈ ((a.tip :: a.rest).filterMap (numbered D.reads)),
        a.rest ≠ [] → check (source im) (source z.image)) := by
  simp only [decision,pinned_eq htab,protectedRoot,↓reduceIte] at admitted
  cases hp : prepare D w b ix with
  | none => simp [hp] at admitted
  | some c =>
    rw [hp] at admitted
    have yes : authorize key c.toProposal receipt = true := by simpa using admitted
    have green := receipt_sound trusted refl yes
    simp only [prepare,propose, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hp
    obtain ⟨p,⟨a,ha,q,hq,_,hb,ps,hps,rfl⟩,tip,ht,_,_,Z,hZ,_,he,rfl⟩ := hp
    rw [indexed_eq hD.reads valid.1 htab] at ha
    let z : Root := ⟨tip,q.wanted,[]⟩
    refine ⟨a,q,z,(observe_eq hD.reads).symm.trans ha,hq,ht,
      ⟨passed hb,rfl,green _ List.mem_cons_self⟩,?_,?_⟩
    · intro xs ys cut
      obtain ⟨t,ext,reach,views,whole⟩ := audit_sound hl valid hD protectedRoot htab ha hZ cut
      rw [loadB_eq] at hl
      refine ⟨t,(load_append hl xs ys).trans ext,reach,views,?_⟩
      intro x y
      rcases views.2 with ⟨old,_⟩ | ⟨_,done,_⟩
      · have impossible := congrArg List.length (passed he)
        rw [(whole x y).main,old,hD.reads.main] at impossible
        simp at impossible
      · exact done
    · intro im mem multi
      apply green
      apply List.mem_cons_of_mem
      exact parents_mem hps mem multi

theorem Reopens.successor {o l s a z b} (h : Reopens o l s a z b) :
    ∃ t, FState.load (o ++ frames b.objs) (l ++ frames b.recs) = .ok t ∧
      t.Inv ∧ DocReach t ∧ observed t = some z := by
  obtain ⟨t,load,reach,_,full⟩ := h b.objs b.recs
    ⟨b.objs.length,b.recs.length,List.take_length.symm,List.take_length.symm,fun _ => rfl⟩
  exact ⟨t,load,reach.1,reach,full rfl rfl⟩

#print axioms refines
#print axioms Reopens.successor
end Mochi.Remote.Publication
