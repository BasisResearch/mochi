import Mochi.Hot.PastCk
import Mochi.Hot.KeyEnv
import Mochi.Impl.Fast.Proof.StoreInv
import Mochi.Impl.Fast.Proof.StoreRC
import Mochi.Disk.HeadAt

/-!
# C16-R-disk S2: the head at a key from its writers (ancestry)

A key's graph asks its environment whether one writer's op happened before
another's, which the store answers from `env.anc` (every change's ancestor set,
142.7 M entries on Cove). On a store whose dependencies come earlier in store
order (`ordOK`), a change's ancestors are exactly its causal past (`anc_iff`),
which the site reads from the mapped dependency table one change at a time.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-- A path whose first edge is explicit. -/
inductive Path1 {α : Type} (es : List (α × α)) : α → α → Prop
  | one {a c} : (a, c) ∈ es → Path1 es a c
  | step {a m c} : (a, m) ∈ es → Path1 es m c → Path1 es a c

theorem path1_trans {α : Type} {es : List (α × α)} {a b c : α} (h : Path1 es a b) (h' : Path1 es b c) :
    Path1 es a c := by
  induction h with
  | one he => exact .step he h'
  | step he _ ih => exact .step he (ih h')

theorem path1_of {α : Type} {es : List (α × α)} {a b : α} (h : Path' es a b) : Path1 es a b := by
  induction h with
  | edge he => exact .one he
  | trans _ _ ih1 ih2 => exact path1_trans ih1 ih2

section
variable {st : FState} (I : st.Inv)
include I

omit I in
theorem depsOf_some {a : ChangeId} {o : CObj} (h : st.changes[a]? = some o) : depsOf st a = o.deps := by
  simp [depsOf, h]

/-- Dependency edges give ancestors. -/
theorem anc_of_path1 {a c : ChangeId}
    (h : Path1 (st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·)) a c) :
    (st.env.anc.getD a {}).contains c = true := by
  have edge : ∀ {a m : ChangeId}, (a, m) ∈ (st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·)) →
      ∃ o, st.changes[a]? = some o ∧ m ∈ o.deps := by
    intro a m he
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 he
    obtain ⟨d, hd, hdm⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at hdm
    obtain ⟨rfl, rfl⟩ := hdm
    have hc := (I.ordMem i).1 hi
    cases h : st.changes[i]? with
    | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hc
    | some o => exact ⟨o, rfl, by rw [depsOf_some h] at hd; exact hd⟩
  induction h with
  | one he =>
    obtain ⟨o, ho, hd⟩ := edge he
    exact Std.TreeSet.mem_iff_contains.1 ((I.ancEq _ o ho _).2 ⟨_, hd, .inl rfl⟩)
  | step he _ ih =>
    obtain ⟨o, ho, hd⟩ := edge he
    exact Std.TreeSet.mem_iff_contains.1 ((I.ancEq _ o ho _).2 ⟨_, hd, .inr (Std.TreeSet.mem_iff_contains.2 ih)⟩)

/-- Ancestors are reached by dependency edges, when dependencies come earlier. -/
theorem path_of_anc (hk : ordOK st = true) :
    ∀ (j : Nat) (a : ChangeId), st.storeOrder.toList[j]? = some a → ∀ c,
      (st.env.anc.getD a {}).contains c = true →
      Path' (st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·)) a c := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro a ha c hc
    have hj : j < st.storeOrder.toList.length := by
      rcases Nat.lt_or_ge j st.storeOrder.toList.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at ha
    have haj : st.storeOrder.toList[j] = a := by
      rw [List.getElem?_eq_getElem hj] at ha; exact Option.some.inj ha
    have haL : a ∈ st.storeOrder.toList := haj ▸ List.getElem_mem hj
    have hcon := (I.ordMem a).1 haL
    obtain ⟨o, ho⟩ : ∃ o, st.changes[a]? = some o := by
      cases h : st.changes[a]? with
      | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hcon
      | some o => exact ⟨o, rfl⟩
    obtain ⟨d, hd, hcd⟩ := (I.ancEq a o ho c).1 (Std.TreeSet.mem_iff_contains.2 hc)
    have hedge : (a, d) ∈ st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·) :=
      List.mem_flatMap.2 ⟨a, haL, List.mem_map.2 ⟨d, by rw [depsOf_some ho]; exact hd, rfl⟩⟩
    rcases hcd with rfl | hcd
    · exact .edge hedge
    · have hdt : d ∈ st.storeOrder.toList.take j :=
        ordOK_hord hk j hj d (by rw [haj, depsOf_some ho]; exact hd)
      obtain ⟨j', hj', hdj⟩ := List.mem_iff_getElem.1 hdt
      have hlt : j' < j := by
        have := List.length_take_le j st.storeOrder.toList; omega
      have hdj' : st.storeOrder.toList[j']? = some d := by
        rw [List.getElem_take] at hdj
        rw [List.getElem?_eq_getElem (by omega), hdj]
      exact .trans (.edge hedge) (ih j' hlt d hdj' c (Std.TreeSet.mem_iff_contains.1 hcd))

/-- **A change's ancestors are its causal past.** -/
theorem anc_iff (hk : ordOK st = true) {a : ChangeId} (ha : a ∈ st.storeOrder.toList) (c : ChangeId) :
    (st.env.anc.getD a {}).contains c = (pastOf (depsOf st) st.storeOrder.toList a).contains c := by
  apply Bool.eq_iff_iff.2
  rw [mem_pastOf I.ordNodup (ordOK_hord hk) ha]
  constructor
  · intro h
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 ha
    exact path_of_anc I hk j a (by rw [List.getElem?_eq_getElem hj, hja]) c h
  · intro h
    exact anc_of_path1 I (path1_of h)

end

end Mochi.Impl.Agent

/-! ## A line key's document from its writers -/

namespace Mochi.Forge.HeadDisk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

/-- One change's ops at a key, from its `n`-th edit there on. -/
def copsFrom (c : ChangeId) : Nat → List CEdit → List (Nat × COp)
  | _, [] => []
  | n, e :: es => (e.id, ⟨e.id, e.lraw, c, n⟩) :: copsFrom c (n + 1) es

theorem mem_copsFrom (c : ChangeId) : ∀ (n : Nat) (es : List CEdit) (x : Nat) (v : COp), (x, v) ∈ copsFrom c n es →
    ∃ j, ∃ h : j < es.length, x = es[j].id ∧ v = ⟨es[j].id, es[j].lraw, c, n + j⟩
  | _, [], _, _, h => by simp [copsFrom] at h
  | n, e :: es, x, v, h => by
    simp only [copsFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, by simp⟩
    · obtain ⟨j, hj, hx, hv⟩ := mem_copsFrom c (n + 1) es x v h
      refine ⟨j + 1, by simp; omega, by simpa using hx, ?_⟩
      rw [hv]; simp only [List.getElem_cons_succ]; congr 1; omega

theorem fst_copsFrom (c : ChangeId) : ∀ (n : Nat) (es : List CEdit), (copsFrom c n es).map (·.1) = es.map (·.id)
  | _, [] => rfl
  | n, e :: es => by simp [copsFrom, fst_copsFrom c (n + 1) es]

/-- The ops of a key's writers `W`, with their ids. -/
def entsOf (get : ChangeId → Option CObj) (p : Path) (W : List ChangeId) : List (Nat × COp) :=
  W.flatMap fun c => match get c with
    | some o => copsFrom c 0 (atKey o.edits p)
    | none => []

/-- The ids of a key's writers' ops, in order. -/
def idsOf (get : ChangeId → Option CObj) (p : Path) (W : List ChangeId) : List Nat :=
  W.flatMap fun c => match get c with
    | some o => (atKey o.edits p).map (·.id)
    | none => []

theorem fst_entsOf (get : ChangeId → Option CObj) (p : Path) (W : List ChangeId) :
    (entsOf get p W).map (·.1) = idsOf get p W := by
  unfold entsOf idsOf
  rw [List.map_flatMap]
  congr 1; funext c
  cases get c <;> simp [fst_copsFrom]

def insAll (m : Std.HashMap Nat COp) (l : List (Nat × COp)) : Std.HashMap Nat COp :=
  l.foldl (fun m e => m.insert e.1 e.2) m

theorem insAll_some : ∀ (l : List (Nat × COp)) (m : Std.HashMap Nat COp) (x : Nat),
    (m[x]?.isSome ∨ x ∈ l.map (·.1)) → (insAll m l)[x]?.isSome
  | [], _, _, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | e :: l, m, x, h => by
    apply insAll_some l (m.insert e.1 e.2) x
    rw [List.map_cons, List.mem_cons] at h
    rcases h with h | h | h
    · left; rw [Std.HashMap.getElem?_insert]; split <;> simp_all
    · left; rw [Std.HashMap.getElem?_insert]; simp [h]
    · right; exact h

theorem insAll_inv (f : Nat → Option COp) : ∀ (l : List (Nat × COp)) (m : Std.HashMap Nat COp),
    (∀ e ∈ l, f e.1 = some e.2) → (∀ x, m[x]? = none ∨ m[x]? = f x) →
    ∀ x, (insAll m l)[x]? = none ∨ (insAll m l)[x]? = f x
  | [], _, _, hm => hm
  | e :: l, m, hl, hm => by
    apply insAll_inv f l (m.insert e.1 e.2) (fun e' he => hl e' (List.mem_cons_of_mem _ he))
    intro y
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i h; right; rw [← hl e (List.mem_cons_self ..)]; simp at h; rw [h]
    · exact hm y

/-- **Every id inserted holds `f`'s op**, when every entry is `f`'s. -/
theorem insAll_get (f : Nat → Option COp) {l : List (Nat × COp)} (hl : ∀ e ∈ l, f e.1 = some e.2)
    {x : Nat} (hx : x ∈ l.map (·.1)) : (insAll {} l)[x]? = f x := by
  rcases insAll_inv f l {} hl (fun _ => .inl (by simp)) x with h | h
  · have := insAll_some l {} x (.inr hx); rw [h] at this; cases this
  · exact h

/-- The members of `W` that `q` holds of. -/
def keepIn (W : List Nat) (q : Nat → Bool) : NSet :=
  W.foldl (fun r d => if q d then r.insert d else r) {}

theorem keepIn_go (q : Nat → Bool) (x : Nat) : ∀ (W : List Nat) (r : NSet),
    (W.foldl (fun r d => if q d then r.insert d else r) r).contains x = (r.contains x || (W.contains x && q x))
  | [], r => by simp
  | d :: W, r => by
    simp only [List.foldl_cons]
    rw [keepIn_go q x W]
    by_cases hd : q d = true
    · simp only [hd, ↓reduceIte, Std.TreeSet.contains_insert, List.contains_cons]
      by_cases e : d = x
      · subst e; simp [hd]
      · have : (compare d x == .eq) = false := by
          simpa using fun h => e (Std.compare_eq_iff_eq.1 h)
        have e' : (x == d) = false := by simp; exact fun h => e h.symm
        simp [this, e']
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, List.contains_cons]
      by_cases e : x = d
      · subst e; simp [hd]
      · have e' : (x == d) = false := by simpa using e
        simp [e']

theorem keepIn_contains (W : List Nat) (q : Nat → Bool) (x : Nat) :
    (keepIn W q).contains x = (W.contains x && q x) := by
  unfold keepIn; rw [keepIn_go]; simp

/-- The environment of a key's writers `W`: their ops there, and which of them
are in each one's past. -/
def envOf (get : ChangeId → Option CObj) (past : ChangeId → Std.HashSet ChangeId) (p : Path)
    (W : List ChangeId) : Env :=
  ⟨insAll {} (entsOf get p W), KeyEnv.buildMap (fun c => some (keepIn W (past c).contains)) W⟩

/-- **The document at line key `p`**, from its writers on main `W`. -/
def docAt (get : ChangeId → Option CObj) (past : ChangeId → Std.HashSet ChangeId) (p : Path)
    (W : List ChangeId) : Option Lines.Doc :=
  let E := envOf get past p W
  FL.flatten E (FL.apply E (idsOf get p W) FL.empty)

/-- The head at a line key folds its writers' line ids. -/
theorem headFold_go (st : FState) (k : String) (ks : List String) : ∀ (M : List ChangeId) (s : FL),
    M.foldl (fun h i => if (k :: ks) ∈ st.writesOf i then st.applyOwn i (k :: ks) h else h) (.lines s) =
      .lines (FL.apply st.env ((M.filter fun i => decide ((k :: ks) ∈ st.writesOf i)).flatMap
        (st.lineIds · (k :: ks))) s)
  | [], s => rfl
  | i :: M, s => by
    simp only [List.foldl_cons, List.filter_cons]
    by_cases h : (k :: ks) ∈ st.writesOf i
    · simp only [h, ↓reduceIte, decide_true, List.flatMap_cons]
      rw [FState.applyOwn_lines_eq, headFold_go st k ks M, LP.apply_append]; rfl
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact headFold_go st k ks M s

theorem headFold_lines (st : FState) (k : String) (ks : List String) :
    (Mochi.Disk.headFold st (k :: ks)).asLines =
      FL.apply st.env ((st.main.toList.filter fun i => decide ((k :: ks) ∈ st.writesOf i)).flatMap
        (st.lineIds · (k :: ks))) FL.empty := by
  unfold Mochi.Disk.headFold
  rw [show FRC.empty (k :: ks) = .lines FL.empty from rfl, ← Array.foldl_toList, headFold_go]; rfl

section
variable {st : FState} (I : st.Inv)
include I

theorem some_of_main {c : ChangeId} (hc : c ∈ st.main.toList) : ∃ o, st.changes[c]? = some o := by
  have hcon := I.mainReg c hc
  cases h : st.changes[c]? with
  | none => simp [Std.HashMap.contains_eq_isSome_getElem?, h] at hcon
  | some o => exact ⟨o, rfl⟩

/-- Each entry is the store's op at its id, by a writer in `W`. -/
theorem ents_ok {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?) {k : String}
    {ks : List String} {W : List ChangeId} {x : Nat} {v : COp} (h : (x, v) ∈ entsOf get (k :: ks) W) :
    st.env.ops[x]? = some v ∧ v.chg ∈ W := by
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 h
  rw [hg c] at he
  cases ho : st.changes[c]? with
  | none => rw [ho] at he; cases he
  | some o =>
    rw [ho] at he
    obtain ⟨j, hj, hx, hv⟩ := mem_copsFrom c 0 _ x v he
    refine ⟨?_, by rw [hv]; exact hc⟩
    rw [hx, hv, I.opsReg c o ho k ks j hj]; simp

theorem idsOf_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?) {k : String}
    {ks : List String} {W : List ChangeId} (hW : ∀ c ∈ W, c ∈ st.main.toList) :
    idsOf get (k :: ks) W = W.flatMap (st.lineIds · (k :: ks)) := by
  unfold idsOf
  induction W with
  | nil => rfl
  | cons c W ih =>
    simp only [List.flatMap_cons]
    obtain ⟨o, ho⟩ := some_of_main I (hW c (List.mem_cons_self ..))
    rw [hg c, ho, I.lineIds c o ho k ks, ih fun d hd => hW d (List.mem_cons_of_mem _ hd)]

/-- **The writers' environment agrees with the store's on their ops.** -/
theorem envOf_agree (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {past : ChangeId → Std.HashSet ChangeId}
    (hp : ∀ a ∈ st.storeOrder.toList, (past a).contains = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {k : String} {ks : List String} {W : List ChangeId} (hW : ∀ c ∈ W, c ∈ st.main.toList) :
    KeyEnv.Agree (· ∈ idsOf get (k :: ks) W) st.env (envOf get past (k :: ks) W) := by
  have hall : ∀ e ∈ entsOf get (k :: ks) W, st.env.ops[e.1]? = some e.2 :=
    fun e he => (ents_ok I hg (x := e.1) (v := e.2) he).1
  have hops : ∀ i, i ∈ idsOf get (k :: ks) W → st.env.ops[i]? = (envOf get past (k :: ks) W).ops[i]? := by
    intro i hi
    rw [← fst_entsOf] at hi
    exact (insAll_get (fun x => st.env.ops[x]?) hall hi).symm
  have hchg : ∀ i a, i ∈ idsOf get (k :: ks) W → st.env.ops[i]? = some a → a.chg ∈ W := by
    intro i a hi ha
    rw [← fst_entsOf] at hi
    obtain ⟨⟨x, v⟩, he, rfl⟩ := List.mem_map.1 hi
    obtain ⟨h1, h2⟩ := ents_ok I hg he
    rw [h1] at ha; cases ha; exact h2
  refine ⟨hops, fun i o hi ho => (I.envWF i o ho) ▸ hi, ?_⟩
  intro i j a b hi hj ha hb
  have hca := hchg i a hi ha
  have hcb := hchg j b hj hb
  have hbs : b.chg ∈ st.storeOrder.toList := (I.ordMem _).2 (I.mainReg _ (hW _ hcb))
  unfold Env.hb
  congr 1
  show (st.env.anc.getD b.chg {}).contains a.chg =
    ((KeyEnv.buildMap (fun c => some (keepIn W (past c).contains)) W).getD b.chg {}).contains a.chg
  have hm : (KeyEnv.buildMap (fun c => some (keepIn W (past c).contains)) W).getD b.chg ∅ =
      keepIn W (past b.chg).contains := by
    rw [Std.HashMap.getD_eq_getD_getElem?, KeyEnv.buildMap_mem _ hcb]; rfl
  rw [hm, keepIn_contains, List.contains_iff_mem.2 hca, Bool.true_and, anc_iff I hk hbs, hp _ hbs]

/-- **The document at a line key, from its writers on main, is the site's**,
given that the head there is its writers' ops applied in landing order
(`Disk.headFold`, C27-S3 r4's `headFold_eq`). -/
theorem docAt_eq (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {past : ChangeId → Std.HashSet ChangeId}
    (hp : ∀ a ∈ st.storeOrder.toList, (past a).contains = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {k : String} {ks : List String} (HF : st.head.get (k :: ks) = Mochi.Disk.headFold st (k :: ks))
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ((k :: ks) ∈ st.writesOf i)) :
    docAt get past (k :: ks) W = FL.flatten st.env (st.head.get (k :: ks)).asLines := by
  have hWm : ∀ c ∈ W, c ∈ st.main.toList := fun c hc => by
    rw [hW] at hc; exact (List.mem_filter.1 hc).1
  have A := envOf_agree I hk hg hp (k := k) (ks := ks) hWm
  obtain ⟨e, hinv⟩ := KeyEnv.apply_agree A (idsOf get (k :: ks) W) (fun _ hi => hi) (KeyEnv.empty_inv _)
  rw [HF, headFold_lines, ← hW, ← idsOf_eq I hg hWm, KeyEnv.flatten_agree A hinv, e]
  rfl

end

/-! ## With each past as a function (`AncBits.pastBits`) -/

/-- The environment of a key's writers `W`: their ops there, and which of them
are in each one's past. -/
def envOfB (get : ChangeId → Option CObj) (pb : ChangeId → ChangeId → Bool) (p : Path)
    (W : List ChangeId) : Env :=
  ⟨insAll {} (entsOf get p W), KeyEnv.buildMap (fun c => some (keepIn W (pb c))) W⟩

/-- **The document at line key `p`**, from its writers on main `W`. -/
def docAtB (get : ChangeId → Option CObj) (pb : ChangeId → ChangeId → Bool) (p : Path)
    (W : List ChangeId) : Option Lines.Doc :=
  let E := envOfB get pb p W
  FL.flatten E (FL.apply E (idsOf get p W) FL.empty)

section
variable {st : FState} (I : st.Inv)
include I

/-- **The writers' environment agrees with the store's on their ops.** -/
theorem envOfB_agree (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {pb : ChangeId → ChangeId → Bool}
    (hp : ∀ a ∈ st.storeOrder.toList, pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {k : String} {ks : List String} {W : List ChangeId} (hW : ∀ c ∈ W, c ∈ st.main.toList) :
    KeyEnv.Agree (· ∈ idsOf get (k :: ks) W) st.env (envOfB get pb (k :: ks) W) := by
  have hall : ∀ e ∈ entsOf get (k :: ks) W, st.env.ops[e.1]? = some e.2 :=
    fun e he => (ents_ok I hg (x := e.1) (v := e.2) he).1
  have hops : ∀ i, i ∈ idsOf get (k :: ks) W → st.env.ops[i]? = (envOfB get pb (k :: ks) W).ops[i]? := by
    intro i hi
    rw [← fst_entsOf] at hi
    exact (insAll_get (fun x => st.env.ops[x]?) hall hi).symm
  have hchg : ∀ i a, i ∈ idsOf get (k :: ks) W → st.env.ops[i]? = some a → a.chg ∈ W := by
    intro i a hi ha
    rw [← fst_entsOf] at hi
    obtain ⟨⟨x, v⟩, he, rfl⟩ := List.mem_map.1 hi
    obtain ⟨h1, h2⟩ := ents_ok I hg he
    rw [h1] at ha; cases ha; exact h2
  refine ⟨hops, fun i o hi ho => (I.envWF i o ho) ▸ hi, ?_⟩
  intro i j a b hi hj ha hb
  have hca := hchg i a hi ha
  have hcb := hchg j b hj hb
  have hbs : b.chg ∈ st.storeOrder.toList := (I.ordMem _).2 (I.mainReg _ (hW _ hcb))
  unfold Env.hb
  congr 1
  show (st.env.anc.getD b.chg {}).contains a.chg =
    ((KeyEnv.buildMap (fun c => some (keepIn W (pb c))) W).getD b.chg {}).contains a.chg
  have hm : (KeyEnv.buildMap (fun c => some (keepIn W (pb c))) W).getD b.chg ∅ =
      keepIn W (pb b.chg) := by
    rw [Std.HashMap.getD_eq_getD_getElem?, KeyEnv.buildMap_mem _ hcb]; rfl
  rw [hm, keepIn_contains, List.contains_iff_mem.2 hca, Bool.true_and, anc_iff I hk hbs, hp _ hbs]

/-- **The document at a line key, from its writers on main, is the site's**,
given that the head there is its writers' ops applied in landing order
(`Disk.headFold`, C27-S3 r4's `headFold_eq`). -/
theorem docAtB_eq (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {pb : ChangeId → ChangeId → Bool}
    (hp : ∀ a ∈ st.storeOrder.toList, pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {k : String} {ks : List String} (HF : st.head.get (k :: ks) = Mochi.Disk.headFold st (k :: ks))
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ((k :: ks) ∈ st.writesOf i)) :
    docAtB get pb (k :: ks) W = FL.flatten st.env (st.head.get (k :: ks)).asLines := by
  have hWm : ∀ c ∈ W, c ∈ st.main.toList := fun c hc => by
    rw [hW] at hc; exact (List.mem_filter.1 hc).1
  have A := envOfB_agree I hk hg hp (k := k) (ks := ks) hWm
  obtain ⟨e, hinv⟩ := KeyEnv.apply_agree A (idsOf get (k :: ks) W) (fun _ hi => hi) (KeyEnv.empty_inv _)
  rw [HF, headFold_lines, ← hW, ← idsOf_eq I hg hWm, KeyEnv.flatten_agree A hinv, e]
  rfl

end

end Mochi.Forge.HeadDisk
