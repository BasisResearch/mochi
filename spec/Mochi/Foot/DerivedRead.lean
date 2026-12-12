import Mochi.Foot.DerivedSnap

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
open Mochi.Impl.Fast.FState Mochi.Lines

/-- Line-graph evaluation from functional op reads and the persistent ancestor
index. There is no map of all line ops. -/
def killRead (op : Nat → Option COp) (A : Std.HashMap Nat NSet) (o : COp) (s : FL) (e : FEdge) : FL :=
  match e.2.1 with
  | .atom y => if (s.dels.getD y []).any (fun q => match op q with
      | some q => ({ anc := A } : Env).hb o q
      | none => false) then { s with dead := s.dead.insert (eKey e) } else s
  | _ => s

def stepRead (op : Nat → Option COp) (A : Std.HashMap Nat NSet) (o : COp) (s : FL) : FL :=
  let s := { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id }
  match o.raw with
  | .ins u v =>
    let e₁ : FEdge := (u, .atom o.id, o.id, false)
    let e₂ : FEdge := (.atom o.id, v, o.id, true)
    let s := FL.addEdge (FL.addEdge { s with verts := s.verts.insert o.id } e₁) e₂
    killRead op A o (killRead op A o s e₁) e₂
  | .del x =>
    let s := { s with dels := s.dels.insert x (o.id :: s.dels.getD x []) }
    let ks := (s.inc.getD x []).filter fun e => match op e.creator with
      | some c => ({ anc := A } : Env).hb c o
      | none => false
    { s with dead := ks.foldl (fun d e => d.insert (eKey e)) s.dead }

def applyRead (op : Nat → Option COp) (A : Std.HashMap Nat NSet) (l : List Nat) (s : FL) : FL :=
  l.foldl (fun s i => if s.has.contains i then s else match op i with
    | some o => stepRead op A o s
    | none => s) s

def joinRead (op : Nat → Option COp) (A : Std.HashMap Nat NSet) (p : Path) (a b : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree b.treeOps a
  | _ :: _ => .lines (if b.asLines.opsRev.isEmpty then a.asLines else applyRead op A b.asLines.ops a.asLines)

theorem killRead_eq (E : Env) (o : COp) (s : FL) (e : FEdge) :
    killRead (fun x => E.ops[x]?) E.anc o s e = FL.killIns E o s e := rfl

theorem stepRead_eq (E : Env) (o : COp) (s : FL) :
    stepRead (fun x => E.ops[x]?) E.anc o s = FL.step E o s := rfl

theorem applyRead_eq (E : Env) (l : List Nat) (s : FL) :
    applyRead (fun x => E.ops[x]?) E.anc l s = FL.apply E l s := rfl

theorem joinRead_eq (E : Env) (p : Path) (a b : FRC) :
    joinRead (fun x => E.ops[x]?) E.anc p a b = FRC.join E p a b := by cases p <;> rfl

/-- Only dependency lists, one entry per change. -/
def depIndex (obj : Nat → Option CObj) (order : List Nat) : Std.HashMap Nat (List Nat) :=
  KeyEnv.buildMap (fun i => (obj i).map (·.deps)) order

/-- The tree ops of one change, expanded on demand. -/
def treeRead (obj : Nat → Option CObj) (A : Std.HashMap Nat NSet) (i : Nat) (o : CObj) : Array Tree.Op :=
  (treeExp (sortIds ((A.getD i {}).toList.flatMap fun a =>
    ((obj a).map fun q => (atKey q.edits []).map (·.id)).getD [])) (atKey o.edits [])).toArray

theorem treeRead_eq {st : FState} (I : st.Inv) (obj : Nat → Option CObj)
    (hobj : ∀ i, obj i = st.changes[i]?) {i : Nat} {o : CObj} (ho : st.changes[i]? = some o) :
    treeRead obj st.env.anc i o = st.treeOps.getD i #[] := by
  apply Array.toList_inj.1
  simp only [treeRead, List.toList_toArray]
  rw [I.treeOps i o ho]
  congr 2
  apply Mochi.Impl.Fast.flatMap_congr'
  intro a ha
  obtain ⟨q, hq⟩ := get_of_contains (I.ancReg i a (Std.TreeSet.mem_toList.1 ha))
  rw [hobj a, hq, Option.map_some, Option.getD_some, I.treeIds a q hq]

def ownRead (obj : Nat → Option CObj) (writers : Path → List Nat)
    (op : Nat → Option COp) (A : Std.HashMap Nat NSet) (i : Nat) (p : Path) (X : FRC) : FRC :=
  if i ∈ writers p then
    match obj i with
    | none => X
    | some o => match p with
      | [] => FRC.applyTree (treeRead obj A i o) X
      | k :: ks => .lines (applyRead op A ((atKey o.edits (k :: ks)).map (·.id)) X.asLines)
  else X

theorem writer_of_write {st : FState} (I : st.Inv) {i : Nat} {o : CObj}
    (ho : st.changes[i]? = some o) {p : Path} (hp : p ∈ st.writesOf i) :
    i ∈ (writersIx st).getD p [] := by
  unfold writersIx
  rw [← Array.foldr_toList, writers_outer]
  refine ⟨i, I.mem_storeOrder ho, o, ho, rfl, ?_⟩
  rw [I.mem_writesOf ho p] at hp
  have h1 : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  rw [h1] at hp
  have hpath : ∀ e : CEdit, (Mochi.Forge.Thin.thinEdit e).path = e.key := by
    intro e; cases e <;> rfl
  simpa only [Mochi.Forge.Thin.expandT, Change.writes, List.map_map, Function.comp_def, hpath] using hp

theorem ownRead_eq {st : FState} (I : st.Inv) (obj : Nat → Option CObj)
    (writers : Path → List Nat) (hobj : ∀ i, obj i = st.changes[i]?)
    (hw : ∀ p, writers p = (writersIx st).getD p []) {i : Nat} {o : CObj}
    (ho : st.changes[i]? = some o) (p : Path) (X : FRC) (hX : ShapeOK p X) :
    ownRead obj writers (fun x => st.env.ops[x]?) st.env.anc i p X = st.applyOwn i p X := by
  unfold ownRead
  split
  · rw [hobj i, ho]
    dsimp only
    cases p with
    | nil => rw [treeRead_eq I obj hobj ho]; rfl
    | cons k ks =>
      change FRC.lines (applyRead _ _ _ _) = FRC.lines (FL.apply _ (st.lineIds i (k :: ks)) _)
      rw [applyRead_eq, I.lineIds i o ho k ks]
  · rename_i hn
    have hn' : p ∉ st.writesOf i := fun hp => hn (by rw [hw p]; exact writer_of_write I ho hp)
    exact (applyOwn_no_write st i p X hX hn').symm

/-- All snapshots of one key, retaining only that key's graph history. The
objects of unrelated changes are not decoded: their dependency metadata is
in `D`, and `writers` selects the changes whose own ops are needed. -/
def snapMapRead (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (O : OpTable) (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) (p : Path) : Std.HashMap Nat FRC :=
  main.foldl (fun m i => m.insert i (ownRead obj writers (opRd obj O) A i p
    (mergeRead (opRd obj O) A p (fun d => m.getD d (FRC.empty p)) (D.getD i [])))) {}
where
  mergeRead (op : Nat → Option COp) (A : Std.HashMap Nat NSet) (p : Path) (get : Nat → FRC) : List Nat → FRC
    | [] => FRC.empty p
    | [d] => get d
    | d :: e :: ds => joinRead op A p (get d) (mergeRead op A p get (e :: ds))

theorem mergeRead_eq (E : Env) (p : Path) (get : Nat → FRC) : ∀ ds,
    snapMapRead.mergeRead (fun x => E.ops[x]?) E.anc p get ds = mergeAt E p get ds
  | [] => rfl
  | [d] => rfl
  | d :: e :: ds => by
    simp only [snapMapRead.mergeRead, mergeAt]
    rw [joinRead_eq, mergeRead_eq E p get (e :: ds)]

theorem mergeAt_shape (E : Env) (p : Path) (get : Nat → FRC)
    (H : ∀ i, ShapeOK p (get i)) : ∀ ds, ShapeOK p (mergeAt E p get ds)
  | [] => shapeOK_empty p
  | [d] => H d
  | d :: e :: ds => by
    cases p with
    | nil => exact ⟨_, _, rfl⟩
    | cons k ks => exact ⟨_, rfl⟩

def MapShape (p : Path) (m : Std.HashMap Nat FRC) : Prop :=
  ∀ i, ShapeOK p (m.getD i (FRC.empty p))

theorem frozenStep_shape (st : FState) (p : Path) (m : Std.HashMap Nat FRC)
    (H : MapShape p m) (i : Nat) : MapShape p (frozenStep st p m i) := by
  intro j
  unfold frozenStep
  rw [Std.HashMap.getD_insert]
  split
  · exact shapeOK_applyOwn st i p _
  · exact H j

theorem snapMapRead_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (hobj : ∀ i, obj i = st.changes[i]?) (hw : ∀ p, writers p = (writersIx st).getD p [])
    (hm : main = st.main) (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st))
    (A : Std.HashMap Nat NSet) (hA : A = ancIndex (Mochi.Forge.LogF.objsOf st))
    (D : Std.HashMap Nat (List Nat)) (hD : D = depIndex obj O.order) (p : Path) :
    snapMapRead obj writers main O A D p = frozenSnaps st p st.main := by
  have hop : opRd obj O = fun x => st.env.ops[x]? := funext (opRd_eq hl I obj hobj O hO)
  have hlL := hl
  rw [loadB_eq] at hlL
  have ha : A = st.env.anc := by
    rw [hA, objsOf_load hlL I.ordNodup, ← anc_load hlL]
  have hoOrder : O.order = st.storeOrder.toList := by
    rw [hO]
    change (Mochi.Forge.LogF.objsOf st).map (·.id) = _
    rw [objsOf_load hlL I.ordNodup]
    exact (order_load hlL).1.symm
  have hd : ∀ (i : Nat) (o : CObj), st.changes[i]? = some o → D.getD i [] = o.deps := by
    intro i o ho
    have him : i ∈ O.order := by rw [hoOrder]; exact I.mem_storeOrder ho
    have hh := KeyEnv.buildMap_mem (f := fun j => (obj j).map (·.deps)) him
    have hh' : D[i]? = some o.deps := by
      rw [hD]
      change (KeyEnv.buildMap _ O.order)[i]? = _
      rw [hh, hobj i, ho]
      rfl
    rw [Std.HashMap.getD_eq_getD_getElem?, hh']
    rfl
  rw [hm]
  unfold snapMapRead frozenSnaps
  rw [← Array.foldl_toList]
  simp only [hop, ha, mergeRead_eq]
  have aux : ∀ L : List Nat, (∀ i ∈ L, i ∈ st.main.toList) →
      ∀ m, MapShape p m →
      L.foldl (fun m i => m.insert i (ownRead obj writers (fun x => st.env.ops[x]?) st.env.anc i p
        (mergeAt st.env p (fun d => m.getD d (FRC.empty p)) (D.getD i [])))) m =
      L.foldl (frozenStep st p) m := by
    intro L
    induction L with
    | nil => intros; rfl
    | cons i L ih =>
      intro hmem m H
      obtain ⟨o, ho⟩ := get_of_contains (I.mainReg i (hmem i (by simp)))
      have hmrg := mergeAt_shape st.env p (fun d => m.getD d (FRC.empty p)) H o.deps
      rw [List.foldl_cons, List.foldl_cons, hd i o ho,
        ownRead_eq I obj writers hobj hw ho p _ hmrg]
      have heStep : m.insert i (st.applyOwn i p (mergeAt st.env p
          (fun d => m.getD d (FRC.empty p)) o.deps)) = frozenStep st p m i := by
        simp only [frozenStep, ho, Option.map_some, Option.getD_some]
      rw [heStep]
      apply ih (fun j hj => hmem j (by simp [hj])) _ (frozenStep_shape st p m H i)
  apply aux _ (fun i hi => hi) {}
  intro i
  simp only [Std.HashMap.getD_empty]
  exact shapeOK_empty p

/-- Only the ops at one key of a decoded change. -/
def objOpsAt (o : CObj) : Path → List COp
  | [] => []
  | k :: ks => ((atKey o.edits (k :: ks)).zipIdx).map fun (e, j) => ⟨e.id, e.lraw, o.id, j⟩


theorem objOpsAt_reg {st : FState} (I : st.Inv) {c : Nat} {o : CObj}
    (ho : st.changes[c]? = some o) (p : Path) :
    ∀ co ∈ objOpsAt o p, st.env.ops[co.id]? = some co := by
  cases p with
  | nil => simp [objOpsAt]
  | cons k ks =>
    intro co hc
    obtain ⟨⟨e, j⟩, hj, rfl⟩ := List.mem_map.1 hc
    rw [List.mk_mem_zipIdx_iff_getElem?] at hj
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
    have h := I.opsReg c o ho k ks j hlt
    simpa only [he, I.chgId c o ho] using h

/-- A per-key cache backed by the general reader. It is discarded with the
key's graph, and never materialises the store-wide line environment. -/
def keyCache (obj : Nat → Option CObj) (writers : Path → List Nat) (p : Path) : Std.HashMap Nat COp :=
  opsIndex ((writers p).flatMap fun c => (obj c).toList.flatMap fun o => objOpsAt o p)

def cachedOp (obj : Nat → Option CObj) (writers : Path → List Nat) (O : OpTable)
    (p : Path) : Nat → Option COp :=
  let C := keyCache obj writers p
  fun x => match C[x]? with
    | some co => some co
    | none => opRd obj O x

def cacheLookup (C : Std.HashMap Nat COp) (obj : Nat → Option CObj) (O : OpTable) (x : Nat) : Option COp :=
  match C[x]? with
  | some co => some co
  | none => opRd obj O x

theorem cachedOp_lookup (obj : Nat → Option CObj) (writers : Path → List Nat) (O : OpTable) (p : Path) :
    cacheLookup (keyCache obj writers p) obj O = cachedOp obj writers O p := rfl

theorem cachedOp_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (obj : Nat → Option CObj)
    (hobj : ∀ i, obj i = st.changes[i]?) (writers : Path → List Nat)
    (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st)) (p : Path) :
    cachedOp obj writers O p = opRd obj O := by
  have H : ∀ co ∈ ((writers p).flatMap fun c => (obj c).toList.flatMap fun o => objOpsAt o p),
      st.env.ops[co.id]? = some co := by
    intro co hc
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨o, ho, hc⟩ := List.mem_flatMap.1 hc
    have ho' : obj c = some o := by simpa using ho
    rw [hobj c] at ho'
    exact objOpsAt_reg I ho' p co hc
  funext x
  unfold cachedOp keyCache
  cases hc : (opsIndex _)[x]? with
  | none => rfl
  | some co =>
    have he := opsIndex_sub (fun x => st.env.ops[x]?) _ H x co hc
    simp only [Option.some_or]
    exact (he.symm.trans (opRd_eq hl I obj hobj O hO x).symm)

/-- The cached variant computes exactly `snapMapRead`, given its object and
owner-table equations (`snapMapFast_eq`). -/
def snapMapFast (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (O : OpTable) (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) (p : Path) : Std.HashMap Nat FRC :=
  let C := keyCache obj writers p
  let op := cacheLookup C obj O
  main.foldl (fun m i => m.insert i (ownRead obj writers op A i p
    (snapMapRead.mergeRead op A p (fun d => m.getD d (FRC.empty p)) (D.getD i [])))) {}

theorem snapMapFast_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (obj : Nat → Option CObj)
    (hobj : ∀ i, obj i = st.changes[i]?) (writers : Path → List Nat) (main : Array Nat)
    (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st))
    (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) (p : Path) :
    snapMapFast obj writers main O A D p = snapMapRead obj writers main O A D p := by
  unfold snapMapFast
  simp only [cachedOp_lookup]
  rw [cachedOp_eq hl I obj hobj writers O hO p]
  rfl

/-- Tree ids are tiny metadata; read each ancestor's ids here rather than
repeatedly decoding its compact object while expanding tree pasts. -/
def treeIdIndex (obj : Nat → Option CObj) (order : List Nat) : Std.HashMap Nat (List Nat) :=
  KeyEnv.buildMap (fun i => (obj i).map fun o => (atKey o.edits []).map (·.id)) order

def treeReadIndex (TI : Std.HashMap Nat (List Nat)) (A : Std.HashMap Nat NSet)
    (i : Nat) (o : CObj) : Array Tree.Op :=
  (treeExp (sortIds ((A.getD i {}).toList.flatMap fun a => TI.getD a [])) (atKey o.edits [])).toArray

theorem treeReadIndex_eq {st : FState} (I : st.Inv) (obj : Nat → Option CObj)
    (hobj : ∀ i, obj i = st.changes[i]?) (order : List Nat) (horder : order = st.storeOrder.toList)
    (i : Nat) (o : CObj) :
    treeReadIndex (treeIdIndex obj order) st.env.anc i o = treeRead obj st.env.anc i o := by
  unfold treeReadIndex treeRead
  congr 3
  apply Mochi.Impl.Fast.flatMap_congr'
  intro a ha
  obtain ⟨q, hq⟩ := get_of_contains (I.ancReg i a (Std.TreeSet.mem_toList.1 ha))
  have hm : a ∈ order := by rw [horder]; exact I.mem_storeOrder hq
  have h := KeyEnv.buildMap_mem (f := fun j => (obj j).map fun q => (atKey q.edits []).map (·.id)) hm
  unfold treeIdIndex
  rw [Std.HashMap.getD_eq_getD_getElem?, h]

def ownIndexed (obj : Nat → Option CObj) (writers : Path → List Nat) (op : Nat → Option COp)
    (A : Std.HashMap Nat NSet) (TI : Std.HashMap Nat (List Nat)) (i : Nat) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => if i ∈ writers [] then match obj i with
      | some o => FRC.applyTree (treeReadIndex TI A i o) X
      | none => X
    else X
  | _ :: _ => ownRead obj writers op A i p X

theorem ownIndexed_eq {st : FState} (I : st.Inv) (obj : Nat → Option CObj)
    (hobj : ∀ i, obj i = st.changes[i]?) (writers : Path → List Nat) (op : Nat → Option COp)
    (order : List Nat) (horder : order = st.storeOrder.toList) (i : Nat) (p : Path) (X : FRC) :
    ownIndexed obj writers op st.env.anc (treeIdIndex obj order) i p X =
      ownRead obj writers op st.env.anc i p X := by
  cases p with
  | nil =>
    unfold ownIndexed ownRead
    split
    · cases ho : obj i with
      | none => rfl
      | some o => simp only [treeReadIndex_eq I obj hobj order horder]
    · rfl
  | cons k ks => rfl

/-- The tree metadata is built once, only for the tree key. -/
def snapMapIndexed (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (O : OpTable) (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) (p : Path) : Std.HashMap Nat FRC :=
  let C := keyCache obj writers p
  let op := cacheLookup C obj O
  let TI := if p.isEmpty then treeIdIndex obj O.order else {}
  main.foldl (fun m i => m.insert i (ownIndexed obj writers op A TI i p
    (snapMapRead.mergeRead op A p (fun d => m.getD d (FRC.empty p)) (D.getD i [])))) {}

theorem snapMapIndexed_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (obj : Nat → Option CObj)
    (hobj : ∀ i, obj i = st.changes[i]?) (writers : Path → List Nat) (main : Array Nat)
    (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st))
    (A : Std.HashMap Nat NSet) (hA : A = ancIndex (Mochi.Forge.LogF.objsOf st))
    (D : Std.HashMap Nat (List Nat)) (p : Path) :
    snapMapIndexed obj writers main O A D p = snapMapFast obj writers main O A D p := by
  have hlL := hl
  rw [loadB_eq] at hlL
  have ha : A = st.env.anc := by rw [hA, objsOf_load hlL I.ordNodup, ← anc_load hlL]
  have hoOrder : O.order = st.storeOrder.toList := by
    rw [hO]
    change (Mochi.Forge.LogF.objsOf st).map (·.id) = _
    rw [objsOf_load hlL I.ordNodup]
    exact (order_load hlL).1.symm
  rw [ha]
  cases p with
  | nil =>
    unfold snapMapIndexed snapMapFast
    simp only [List.isEmpty_nil, ↓reduceIte, cachedOp_lookup]
    have he : (fun (m : Std.HashMap Nat FRC) i => m.insert i
        (ownIndexed obj writers (cachedOp obj writers O []) st.env.anc (treeIdIndex obj O.order) i []
          (snapMapRead.mergeRead (cachedOp obj writers O []) st.env.anc []
            (fun d => m.getD d (FRC.empty [])) (D.getD i [])))) =
        (fun m i => m.insert i (ownRead obj writers (cachedOp obj writers O []) st.env.anc i []
          (snapMapRead.mergeRead (cachedOp obj writers O []) st.env.anc []
            (fun d => m.getD d (FRC.empty [])) (D.getD i [])))) := by
      funext m i
      rw [ownIndexed_eq I obj hobj writers _ O.order hoOrder]
    rw [he]
  | cons k ks => rfl

def snapRd (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (O : OpTable) (A : Std.HashMap Nat NSet) (D : Std.HashMap Nat (List Nat)) (i : Nat) (p : Path) : FRC :=
  (snapMapIndexed obj writers main O A D p).getD i (FRC.empty p)

/-- Snapshots of every change on main, at every key, from compact object
reads and the three shared small metadata tables. -/
theorem snapRd_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (obj : Nat → Option CObj) (writers : Path → List Nat) (main : Array Nat)
    (hobj : ∀ i, obj i = st.changes[i]?) (hw : ∀ p, writers p = (writersIx st).getD p [])
    (hm : main = st.main) (O : OpTable) (hO : O = opTable (Mochi.Forge.LogF.objsOf st))
    (A : Std.HashMap Nat NSet) (hA : A = ancIndex (Mochi.Forge.LogF.objsOf st))
    (D : Std.HashMap Nat (List Nat)) (hD : D = depIndex obj O.order) :
    ∀ i ∈ st.main.toList, ∀ p, snapRd obj writers main O A D i p = st.snapAt i p := by
  intro i hi p
  unfold snapRd
  rw [snapMapIndexed_eq hl I obj hobj writers main O hO A hA D p,
    snapMapFast_eq hl I obj hobj writers main O hO A D p,
    snapMapRead_eq hl I obj writers main hobj hw hm O hO A hA D hD p]
  exact frozen_load hl I p i

end Mochi.Foot
