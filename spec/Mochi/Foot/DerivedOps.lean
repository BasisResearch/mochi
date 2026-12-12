import Mochi.Foot.Iface
import Mochi.Disk.OwnSearch
import Mochi.Impl.Fast.Proof.StoreSimSubmit

/-!
# C27-S4-P2: reads derived from compact changes

The ancestor index contains only persistent change-id sets. It never registers
line ops or keeps compact objects. In particular its keys are CHANGE ids.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

/-- Register just the dependency metadata, discarding the decoded object. -/
def ancStep (a : Std.HashMap Nat NSet) (o : CObj) : Std.HashMap Nat NSet :=
  (({ anc := a } : Env).addChange o.id o.deps).anc

/-- The small persistent dependency index; no line environment is constructed. -/
def ancIndex (os : List CObj) : Std.HashMap Nat NSet := os.foldl ancStep {}

theorem ancStep_eq (a : Std.HashMap Nat NSet) (o : CObj) (E : Env)
    (h : a = E.anc) : ancStep a o = (E.addChange o.id o.deps).anc := by
  subst h
  rfl

/-- Ancestors through replay depend only on submitted objects, in store order. -/
theorem anc_replay : ∀ (rs : List (Record Cli.Hash)) (st st' : FState),
    rs.foldlM FState.replay st = .ok st' →
      st'.env.anc = (rs.filterMap (subObj st.objs)).foldl ancStep st.env.anc
  | [], st, st', h => by cases h; rfl
  | r :: rs, st, st', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : FState.replay st r with
    | error e => rw [hr] at h; cases h
    | ok t =>
      rw [hr] at h
      have ih := anc_replay rs t st' h
      cases r with
      | land c =>
        unfold FState.replay at hr
        cases hl : st.land c with
        | none => simp [hl] at hr
        | some s =>
          simp only [hl, bind, Option.bind, pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          rw [ih, KeyEnv.land_env hl, (Mochi.Disk.land_changes hl).2]
          simp [List.filterMap_cons, subObj]
      | submit hh =>
        unfold FState.replay at hr
        cases ho : st.objs.getObj cobjC hh with
        | none => simp [ho] at hr
        | some o =>
          simp only [ho, bind, Option.bind] at hr
          cases hs : st.submit o with
          | none => simp [hs] at hr
          | some s =>
            simp only [hs, pure, Except.pure, Except.ok.injEq] at hr
            subst hr
            rw [ih, (Mochi.Disk.submit_changes hs).2.2, (Mochi.Impl.Fast.submit_facts hs).anc]
            simp only [List.filterMap_cons, subObj, ho, List.foldl_cons]
            rfl

/-- The ancestor index is exactly the loaded state's ancestor map, including
absence for ids that have never been submitted. No causal-order assumption. -/
theorem anc_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    st.env.anc = ancIndex (subsSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD [])) := by
  unfold FState.load at h
  rcases hf : readFrames o with ⟨fs, tail⟩
  rcases hr : readRecords Codec.bytes l with ⟨rs?, ok⟩
  simp only [hf, hr] at h
  cases ht : tail.isEmpty <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases ho : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => simp [ho] at h
  | some os =>
    simp only [ho] at h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    cases hrs : rs? with
    | none => simp [hrs] at h
    | some rs =>
      simp only [hrs] at h
      rw [anc_replay rs _ st h]
      simp only [Option.getD_some]
      unfold ancIndex subsSpec
      congr 2
      funext r
      cases r with
      | submit hh => exact getObj_table ho hh
      | land _ => rfl

/-- Read a change's ancestors through the dependency index. The object and
writer arguments agree with the other derived reads' interface. -/
def ancRd (_obj : ChangeId → Option CObj) (_writers : Path → List ChangeId)
    (T : Std.HashMap Nat NSet) (x : Nat) : Option NSet := T[x]?

theorem ancRd_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv)
    (obj : ChangeId → Option CObj) (writers : Path → List ChangeId)
    (hobj : ∀ i, obj i = st.changes[i]?)
    (hw : ∀ p, writers p = (writersIx st).getD p [])
    (T : Std.HashMap Nat NSet) (hT : T = ancIndex (Mochi.Forge.LogF.objsOf st)) :
    ∀ x, ancRd obj writers T x = st.env.anc[x]? := by
  have h := hl
  rw [loadB_eq] at h
  rw [hT, objsOf_load h hi.ordNodup, ← anc_load h]
  intro x
  rfl

/-- One small owner row per nonempty change, plus its store order. Binary
search is a hint: a failed hint falls back to the order, so correctness does
not assume monotone imported ids. -/
structure OpTable where
  rows : Array (Nat × ChangeId)
  order : List ChangeId
  cache : Std.HashMap Nat COp

/-- Compact line ops, with their positions counted separately at each key. -/
def objOps (o : CObj) : List COp :=
  (keysOf o).flatMap fun p => ((lopsOf o p).zipIdx).map fun (ir, j) =>
    ⟨ir.1, ir.2, o.id, j⟩

def opsIndex (ops : List COp) : Std.HashMap Nat COp := ops.foldl (fun m co => m.insert co.id co) {}

/-- Retain one prepared change's ops, to bound the cost of repeated reads of
an initial import. The metadata table never retains all decoded changes. -/
def largestObj : List CObj → Option CObj
  | [] => none
  | o :: os => match largestObj os with
    | none => some o
    | some q => if o.edits.length < q.edits.length then some q else some o

theorem largestObj_mem : ∀ (os : List CObj) (o : CObj), largestObj os = some o → o ∈ os
  | [], _, h => by cases h
  | q :: os, o, h => by
    cases he : largestObj os with
    | none => simp only [largestObj, he, Option.some.injEq] at h; subst h; simp
    | some v =>
      simp only [largestObj, he] at h
      by_cases hcmp : q.edits.length < v.edits.length
      · simp only [hcmp, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_of_mem _ (largestObj_mem os v he)
      · simp only [hcmp, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self

def opTable (os : List CObj) : OpTable :=
  ⟨(os.filterMap fun o => o.edits.head?.map fun e => (e.id, o.id)).toArray,
    os.map (·.id), opsIndex ((largestObj os).toList.flatMap objOps)⟩

def opIn (o : CObj) (x : Nat) : Option COp := (objOps o).find? (·.id == x)

def opGet (obj : ChangeId → Option CObj) (c x : Nat) : Option COp :=
  (obj c).bind fun o => opIn o x

def opRdBase (obj : ChangeId → Option CObj) (T : OpTable) (x : Nat) : Option COp :=
  let hint := (ownerOfA T.rows x).bind fun c => opGet obj c x
  match hint with
  | some co => some co
  | none => T.order.findSome? fun c => opGet obj c x

theorem objOps_reg {st : FState} (I : st.Inv) {c : Nat} {o : CObj}
    (ho : st.changes[c]? = some o) : ∀ co ∈ objOps o, st.env.ops[co.id]? = some co := by
  intro co hco
  obtain ⟨p, hp, hco⟩ := List.mem_flatMap.1 hco
  obtain ⟨⟨⟨i, r⟩, j⟩, hj, rfl⟩ := List.mem_map.1 hco
  have hpn := ((mem_keysOf o p).1 hp).1
  cases p with
  | nil => exact (hpn rfl).elim
  | cons k ks =>
   
    rw [List.mk_mem_zipIdx_iff_getElem?] at hj
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.1 hj
    have hr := I.opsReg c o ho k ks j (by simpa [lopsOf_eq] using hj)
    simp only [lopsOf_eq, List.getElem_map] at he
    have h1 := congrArg (·.1) he
    have h2 := congrArg (·.2) he
    dsimp only at h1 h2
    rw [h1, h2] at hr
    simpa only [I.chgId c o ho] using hr

theorem opIn_sound {st : FState} (I : st.Inv) {c x : Nat} {o : CObj} {co : COp}
    (ho : st.changes[c]? = some o) (hc : opIn o x = some co) :
    st.env.ops[x]? = some co := by
  have hm := List.mem_of_find?_eq_some hc
  have hx : co.id = x := by simpa using List.find?_some hc
  rw [← hx]
  exact objOps_reg I ho co hm

theorem opIn_exists {st : FState} (I : st.Inv) {c x : Nat} {o : CObj}
    (ho : st.changes[c]? = some o) {k : String} {ks : List String}
    (hx : x ∈ (atKey o.edits (k :: ks)).map (·.id)) : (opIn o x).isSome := by
  obtain ⟨e, he, hx⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem he
  subst he
  have hp : k :: ks ∈ keysOf o := (mem_keysOf o _).2 ⟨by simp,
    ⟨_, (atKey_sub (List.getElem_mem hj)).1, (atKey_sub (List.getElem_mem hj)).2⟩⟩
  have hmem : (⟨((atKey o.edits (k :: ks))[j]).id,
      ((atKey o.edits (k :: ks))[j]).lraw, o.id, j⟩ : COp) ∈ objOps o := by
    apply List.mem_flatMap.2
    refine ⟨k :: ks, hp, ?_⟩
    apply List.mem_map.2
    refine ⟨((((atKey o.edits (k :: ks))[j]).id,
      ((atKey o.edits (k :: ks))[j]).lraw), j), ?_, rfl⟩
    rw [List.mk_mem_zipIdx_iff_getElem?, lopsOf_eq]
    simp [hj]
  unfold opIn
  rw [List.isSome_find?, List.any_eq_true]
  exact ⟨_, hmem, by simpa using hx⟩

theorem opRdBase_eq {ob lb : ByteArray} {st : FState}
    (_hl : FState.loadB ob lb = .ok st) (hi : st.Inv)
    (obj : ChangeId → Option CObj) (hobj : ∀ i, obj i = st.changes[i]?)
    (T : OpTable) (hT : T = opTable (Mochi.Forge.LogF.objsOf st)) :
    ∀ x, opRdBase obj T x = st.env.ops[x]? := by
  intro x
  have hs : ∀ c co, opGet obj c x = some co → st.env.ops[x]? = some co := by
    intro c co hc
    unfold opGet at hc
    rw [hobj c] at hc
    cases ho : st.changes[c]? with
    | none => simp [ho] at hc
    | some o =>
      simp only [ho, Option.bind_some] at hc
      exact opIn_sound hi ho hc
  have hc : (st.env.ops[x]?).isSome → (T.order.findSome? fun c => opGet obj c x).isSome := by
    intro hx
    obtain ⟨co, hco⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨hc, o, ho, k, ks, hx⟩ := hi.opsChg x co hco
    have hmem : co.chg ∈ T.order := by
      rw [hT]
      unfold opTable Mochi.Forge.LogF.objsOf
      simp only [List.mem_map, List.mem_filterMap]
      exact ⟨o, ⟨co.chg, (hi.ordMem _).2 hc, ho⟩, hi.chgId _ _ ho⟩
    rw [List.isSome_findSome?, List.any_eq_true]
    refine ⟨co.chg, hmem, ?_⟩
    simp only [opGet, hobj, ho, Option.bind_some]
    exact opIn_exists hi ho hx
  unfold opRdBase
  generalize hh : (ownerOfA T.rows x).bind (fun c => opGet obj c x) = hint
  have hhS : ∀ co, hint = some co → st.env.ops[x]? = some co := by
    intro co hh'
    rw [← hh] at hh'
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 hh'
    exact hs c co h
  cases hint with
  | some co => exact (hhS co rfl).symm
  | none =>
    simp only [Option.none_or]
    cases hf : T.order.findSome? (fun c => opGet obj c x) with
    | some co =>
      obtain ⟨c, _, h⟩ := List.exists_of_findSome?_eq_some hf
      exact (hs c co h).symm
    | none =>
      cases he : st.env.ops[x]? with
      | none => rfl
      | some co => have := hc (by simp [he]); simp [hf] at this

theorem opsIndex_sub (f : Nat → Option COp) (ops : List COp)
    (H : ∀ co ∈ ops, f co.id = some co) : ∀ x co, (opsIndex ops)[x]? = some co → f x = some co := by
  suffices ∀ (L : List COp), (∀ co ∈ L, f co.id = some co) →
      ∀ (m : Std.HashMap Nat COp), (∀ x co, m[x]? = some co → f x = some co) →
      ∀ x co, (L.foldl (fun m q => m.insert q.id q) m)[x]? = some co → f x = some co from
    this ops H {} (by simp)
  intro L
  induction L with
  | nil => intros h m hm; exact hm
  | cons q L ih =>
    intro h m hm
    apply ih (fun co hc => h co (by simp [hc])) (m.insert q.id q)
    intro x co hc
    rw [Std.HashMap.getElem?_insert] at hc
    split at hc
    · rename_i hx
      have hx' : q.id = x := by simpa using hx
      cases hc
      rw [← hx']
      exact h q (by simp)
    · exact hm x co hc


/-- Read one op by id. One prepared change bounds the initial-import case;
all other reads use the owner hint with its complete fallback. -/
def opRd (obj : ChangeId → Option CObj) (T : OpTable) (x : Nat) : Option COp :=
  match T.cache[x]? with
  | some co => some co
  | none => opRdBase obj T x

theorem opRd_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv)
    (obj : ChangeId → Option CObj) (hobj : ∀ i, obj i = st.changes[i]?)
    (T : OpTable) (hT : T = opTable (Mochi.Forge.LogF.objsOf st)) :
    ∀ x, opRd obj T x = st.env.ops[x]? := by
  have hc : ∀ co ∈ ((largestObj (Mochi.Forge.LogF.objsOf st)).toList.flatMap objOps),
      st.env.ops[co.id]? = some co := by
    intro co hco
    obtain ⟨o, ho, hco⟩ := List.mem_flatMap.1 hco
    have hlargest : largestObj (Mochi.Forge.LogF.objsOf st) = some o := by simpa using ho
    have hm := largestObj_mem _ o hlargest
    unfold Mochi.Forge.LogF.objsOf at hm
    obtain ⟨c, _, hm⟩ := List.mem_filterMap.1 hm
    exact objOps_reg hi hm co hco
  intro x
  unfold opRd
  rw [hT]
  change (match (opsIndex _)[x]? with
    | some co => some co
    | none => opRdBase obj (opTable _) x) = _
  cases he : (opsIndex _)[x]? with
  | none => exact opRdBase_eq hl hi obj hobj _ rfl x
  | some co =>
    simp only [Option.some_or]
    exact (opsIndex_sub (fun x => st.env.ops[x]?) _ hc x co he).symm

/-- Prepare a single object's ops when a caller will read many ids of that
object. Memory is bounded by that one change. Rows/order stay shared. -/
def prepareOpTable (obj : Nat → Option CObj) (T : OpTable) (c : Nat) : OpTable :=
  {T with cache := opsIndex ((obj c).toList.flatMap objOps)}

/-- Preparing any change preserves EVERY op read, including ids belonging to
other changes and absent ids. -/
theorem prepareOpTable_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (obj : Nat → Option CObj) (hobj : ∀ i, obj i = st.changes[i]?)
    (T : OpTable) (hT : T = opTable (Mochi.Forge.LogF.objsOf st)) (c : Nat) :
    ∀ x, opRd obj (prepareOpTable obj T c) x = opRd obj T x := by
  have H : ∀ co ∈ ((obj c).toList.flatMap objOps), st.env.ops[co.id]? = some co := by
    intro co hc
    obtain ⟨o, ho, hc⟩ := List.mem_flatMap.1 hc
    have ho' : obj c = some o := by simpa using ho
    rw [hobj c] at ho'
    exact objOps_reg I ho' co hc
  intro x
  rw [opRd_eq hl I obj hobj T hT x]
  unfold opRd prepareOpTable
  change (match (opsIndex _)[x]? with
    | some co => some co
    | none => opRdBase obj T x) = _
  cases he : (opsIndex _)[x]? with
  | none => exact opRdBase_eq hl I obj hobj T hT x
  | some co => exact (opsIndex_sub (fun x => st.env.ops[x]?) _ H x co he).symm

end Mochi.Foot
