import Mochi.Impl.Fast.Lines
import Mochi.Impl.Fast.Cli
import Mochi.Impl.Fast.LoadAppend
import Mochi.Impl.Fast.Proof.StoreInv

/-!
# C27 S3: a key's line graph needs only that key's ops

A line graph (`FL`) asks its environment two things: the op with a given id
(`Env.ops`) and whether one op happened before another (`Env.hb`). It asks
only about ids it already holds (its ops, the creators of its edges, its
deletes) and the op being applied. So two environments that agree on a set of
ids `P` (the same op at each, the same order between them: `Agree`) build the
same graph from ids in `P` (`apply_agree`) and flatten it the same way
(`flatten_agree`).

This is what lets a landing build the graph of one key from that key's history
alone (its writers' ops there, and ancestry among those writers), instead of
the whole store's environment (C27-S3: on Cove the environment's ancestor sets
are 142.7 M entries).
-/

namespace Mochi.Impl.Fast.KeyEnv

open Mochi.Lines

/-- `E` and `E'` agree on the ids in `P`: the same op at each, ops of ids in
`P` have ids in `P`, and the same happens-before between them. -/
structure Agree (P : Nat → Prop) (E E' : Env) : Prop where
  ops : ∀ i, P i → E.ops[i]? = E'.ops[i]?
  ids : ∀ i o, P i → E.ops[i]? = some o → P o.id
  hb : ∀ i j a b, P i → P j → E.ops[i]? = some a → E.ops[j]? = some b → E.hb a b = E'.hb a b

/-- Every id a graph refers to is in `P`. -/
structure Inv (P : Nat → Prop) (s : FL) : Prop where
  ops : ∀ i ∈ s.opsRev, P i
  dels : ∀ y q, q ∈ s.dels.getD y [] → P q
  inc : ∀ x (e : FEdge), e ∈ s.inc.getD x [] → P e.creator

/-- The ops' lookups, with the op found: each is some op of an id in `P`. -/
def Found (P : Nat → Prop) (E : Env) (o : COp) : Prop := ∃ i, P i ∧ E.ops[i]? = some o

theorem any_congr_mem {α} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem filter_congr_mem {α} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.filter f = l.filter g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    rw [h a (List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem nmap_getD_insert {β} (m : NMap β) (k y : Nat) (v d : β) :
    (m.insert k v).getD y d = if k = y then v else m.getD y d := by
  rw [Std.TreeMap.getD_insert]
  by_cases h : k = y
  · subst h; simp
  · have : compare k y ≠ .eq := fun e => h (Std.compare_eq_iff_eq.1 e)
    simp [this, h]

theorem addEdge_dels (s : FL) (e : FEdge) : (FL.addEdge s e).dels = s.dels := by
  unfold FL.addEdge; split <;> rfl

theorem addEdge_inv {P : Nat → Prop} {s : FL} (h : Inv P s) {e : FEdge} (he : P e.creator) :
    Inv P (FL.addEdge s e) := by
  unfold FL.addEdge
  split
  · next y _ =>
    refine ⟨h.ops, h.dels, ?_⟩
    intro x e' hm
    simp only [nmap_getD_insert] at hm
    split at hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact he
      · subst_vars; exact h.inc _ _ hm
    · exact h.inc _ _ hm
  · exact ⟨h.ops, h.dels, h.inc⟩

theorem killIns_agree {P : Nat → Prop} {E E' : Env} (A : Agree P E E') {o : COp} (ho : Found P E o)
    {s : FL} (hs : ∀ y q, q ∈ s.dels.getD y [] → P q) (e : FEdge) :
    FL.killIns E o s e = FL.killIns E' o s e := by
  unfold FL.killIns
  split
  · next y _ =>
    congr 1
    congr 1
    apply any_congr_mem
    intro q hq
    have hp := hs y q hq
    rw [← A.ops q hp]
    split
    · next b hb =>
      obtain ⟨i, hi, hio⟩ := ho
      exact A.hb i q o b hi hp hio hb
    · rfl
  · rfl

theorem killIns_dels (E : Env) (o : COp) (s : FL) (e : FEdge) : (FL.killIns E o s e).dels = s.dels := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl

theorem killIns_inv {P : Nat → Prop} (E : Env) (o : COp) {s : FL} (h : Inv P s) (e : FEdge) :
    Inv P (FL.killIns E o s e) := by
  unfold FL.killIns; split
  · split
    · exact ⟨h.ops, h.dels, h.inc⟩
    · exact h
  · exact h

/-- **One op: the same step**, and the result refers to ids in `P` only. -/
theorem step_agree {P : Nat → Prop} {E E' : Env} (A : Agree P E E') {o : COp} (ho : Found P E o)
    {s : FL} (h : Inv P s) : FL.step E o s = FL.step E' o s ∧ Inv P (FL.step E o s) := by
  have hid : P o.id := by obtain ⟨i, hi, hio⟩ := ho; exact A.ids i o hi hio
  have h1 : Inv P { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id } :=
    ⟨fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hid
      · exact h.ops i hi, h.dels, h.inc⟩
  unfold FL.step
  cases hr : o.raw with
  | ins u v =>
    simp only
    have h2 : Inv P { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id, verts := s.verts.insert o.id } :=
      ⟨h1.ops, h1.dels, h1.inc⟩
    have h3 := addEdge_inv (addEdge_inv h2 (e := (u, .atom o.id, o.id, false)) hid) (e := (.atom o.id, v, o.id, true)) hid
    have h4 := killIns_inv E o h3 (u, .atom o.id, o.id, false)
    refine ⟨?_, killIns_inv E o h4 _⟩
    rw [killIns_agree A ho h4.dels, killIns_agree A ho h3.dels]
  | del x =>
    simp only
    have hd : ∀ y q, q ∈ (s.dels.insert x (o.id :: s.dels.getD x [])).getD y [] → P q := by
      intro y q hq
      rw [nmap_getD_insert] at hq
      split at hq
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hid
        · subst_vars; exact h.dels _ _ hq
      · exact h.dels _ _ hq
    refine ⟨?_, ⟨h1.ops, hd, h.inc⟩⟩
    congr 2
    apply filter_congr_mem
    intro e he
    have hp := h.inc x e he
    rw [← A.ops _ hp]
    split
    · next c hc =>
      obtain ⟨i, hi, hio⟩ := ho
      exact A.hb _ i c o hp hi hc hio
    · rfl

/-- **Applying ids of `P`: the same graph**, referring to ids in `P` only. -/
theorem apply_agree {P : Nat → Prop} {E E' : Env} (A : Agree P E E') :
    ∀ (l : List Nat) {s : FL}, (∀ i ∈ l, P i) → Inv P s →
      FL.apply E l s = FL.apply E' l s ∧ Inv P (FL.apply E l s)
  | [], s, _, h => ⟨rfl, h⟩
  | i :: l, s, hl, h => by
    have hi := hl i List.mem_cons_self
    have hl' : ∀ j ∈ l, P j := fun j hj => hl j (List.mem_cons_of_mem i hj)
    unfold FL.apply
    simp only [List.foldl_cons]
    rw [← A.ops i hi]
    by_cases hc : s.has.contains i = true
    · simp only [hc, ↓reduceIte]
      exact apply_agree A l hl' h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases ho : E.ops[i]? with
      | none => exact apply_agree A l hl' h
      | some o =>
        obtain ⟨e1, h1⟩ := step_agree A ⟨i, hi, ho⟩ h
        dsimp only
        rw [← e1]
        exact apply_agree A l hl' h1

theorem empty_inv (P : Nat → Prop) : Inv P FL.empty :=
  ⟨fun _ h => by simp [FL.empty] at h, fun y q h => by simp [FL.empty] at h,
    fun x e h => by simp [FL.empty] at h⟩

theorem foldlM_ordStep_agree {P : Nat → Prop} {E E' : Env} (A : Agree P E E') :
    ∀ (l : List Nat) (st : FL.OrdSt), (∀ i ∈ l, P i) → l.foldlM (FL.ordStep E) st = l.foldlM (FL.ordStep E') st
  | [], _, _ => rfl
  | i :: l, st, hl => by
    simp only [List.foldlM_cons]
    have : FL.ordStep E st i = FL.ordStep E' st i := by
      unfold FL.ordStep; rw [A.ops i (hl i List.mem_cons_self)]
    rw [this]
    cases FL.ordStep E' st i with
    | none => rfl
    | some st' => exact foldlM_ordStep_agree A l st' fun j hj => hl j (List.mem_cons_of_mem i hj)

/-- **Flattening a graph of ids in `P`: the same lines.** -/
theorem flatten_agree {P : Nat → Prop} {E E' : Env} (A : Agree P E E') {s : FL} (h : Inv P s) :
    FL.flatten E s = FL.flatten E' s := by
  have ho : FL.order E s = FL.order E' s := by
    unfold FL.order
    rw [foldlM_ordStep_agree A s.ops {} fun i hi => h.ops i (by simpa [FL.ops] using hi)]
  unfold FL.flatten
  rw [ho]

/-! ## The environment of one key

`Env.restrict E ids`: only the ops of `ids`, and for each of their changes its
ancestors among those changes. It agrees with `E` on `ids` (`restrict_agree`,
when `E` files each op under its own id, as `Env.addOps` does), so a key's
graph built from its ids is the same in it (`apply_agree`, `flatten_agree`).
Its size is the key's history (ops, and pairs of its writers), not the store's. -/

/-- A map of `f k` for each `k` of `l` where it is defined. -/
def buildMap {β} (f : Nat → Option β) (l : List Nat) : Std.HashMap Nat β :=
  l.foldl (fun m k => match f k with | some v => m.insert k v | none => m) {}

section buildMap
variable {β : Type} (f : Nat → Option β)

theorem buildMap_keep : ∀ (l : List Nat) (m : Std.HashMap Nat β) (k : Nat), m[k]? = f k →
    (l.foldl (fun m k => match f k with | some v => m.insert k v | none => m) m)[k]? = f k
  | [], _, _, h => h
  | j :: l, m, k, h => by
    simp only [List.foldl_cons]
    apply buildMap_keep l
    cases hj : f j with
    | none => exact h
    | some v =>
      simp only [Std.HashMap.getElem?_insert]
      split
      · next e => have : j = k := by simpa using e
                  subst this; exact hj.symm
      · exact h

theorem buildMap_inv : ∀ (l : List Nat) (m : Std.HashMap Nat β), (∀ j, m[j]? = none ∨ m[j]? = f j) →
    ∀ j, (l.foldl (fun m k => match f k with | some v => m.insert k v | none => m) m)[j]? = none ∨
      (l.foldl (fun m k => match f k with | some v => m.insert k v | none => m) m)[j]? = f j
  | [], _, h => h
  | i :: l, m, h => by
    simp only [List.foldl_cons]
    apply buildMap_inv l
    intro j
    cases hi : f i with
    | none => exact h j
    | some v =>
      simp only [Std.HashMap.getElem?_insert]
      split
      · next e => have : i = j := by simpa using e
                  subst this; exact .inr hi.symm
      · exact h j

theorem buildMap_get : ∀ (l : List Nat) (m : Std.HashMap Nat β), (∀ j, m[j]? = none ∨ m[j]? = f j) →
    ∀ k ∈ l, (l.foldl (fun m k => match f k with | some v => m.insert k v | none => m) m)[k]? = f k
  | [], _, _, k, hk => by simp at hk
  | i :: l, m, h, k, hk => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hk with rfl | hk
    · apply buildMap_keep
      cases hi : f k with
      | none => rcases h k with h | h <;> simp [h, hi]
      | some v => simp
    · apply buildMap_get l _ _ k hk
      intro j
      cases hi : f i with
      | none => exact h j
      | some v =>
        simp only [Std.HashMap.getElem?_insert]
        split
        · next e => have : i = j := by simpa using e
                    subst this; exact .inr hi.symm
        · exact h j

theorem buildMap_mem {l : List Nat} {k : Nat} (hk : k ∈ l) : (buildMap f l)[k]? = f k :=
  buildMap_get f l {} (fun _ => .inl (by simp)) k hk

end buildMap

/-- The members of `s` among `cs`. -/
def keepSet (cs : List Nat) (s : NSet) : NSet :=
  cs.foldl (fun r d => if s.contains d then r.insert d else r) {}

theorem keepSet_go (s : NSet) (x : Nat) : ∀ (cs : List Nat) (r : NSet),
    (cs.foldl (fun r d => if s.contains d then r.insert d else r) r).contains x =
      (r.contains x || (cs.contains x && s.contains x))
  | [], r => by simp
  | d :: cs, r => by
    simp only [List.foldl_cons]
    rw [keepSet_go s x cs]
    by_cases hd : s.contains d = true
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

theorem keepSet_contains (cs : List Nat) (s : NSet) (x : Nat) :
    (keepSet cs s).contains x = (cs.contains x && s.contains x) := by
  unfold keepSet; rw [keepSet_go]; simp

/-- `l` without repeats and without members of `s`. -/
def dedupN : List Nat → NSet → List Nat
  | [], _ => []
  | x :: l, s => if s.contains x then dedupN l s else x :: dedupN l (s.insert x)

theorem mem_dedupN : ∀ (l : List Nat) (s : NSet) (x : Nat), x ∈ dedupN l s ↔ (x ∈ l ∧ s.contains x = false)
  | [], _, _ => by simp [dedupN]
  | y :: l, s, x => by
    unfold dedupN
    by_cases hy : s.contains y = true
    · simp only [hy, ↓reduceIte, mem_dedupN l s x, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · rw [hy] at h2; cases h2
        · exact ⟨h1, h2⟩
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupN l _ x,
        Std.TreeSet.contains_insert, Bool.or_eq_false_iff]
      by_cases e : x = y
      · subst e; simp only [true_or, true_and]
        exact iff_of_true trivial (Bool.eq_false_iff.2 hy)
      · have : (compare y x == .eq) = false := by
          simpa using fun h => e (Std.compare_eq_iff_eq.1 h).symm
        simp [e, this]

/-- The changes of the ops of `ids`, each once. -/
def chgsOf (E : Env) (ids : List Nat) : List Nat := dedupN ((ids.filterMap fun i => E.ops[i]?).map (·.chg)) {}

/-- The environment of the ops `ids` alone. -/
def _root_.Mochi.Impl.Fast.Env.restrict (E : Env) (ids : List Nat) : Env :=
  let cs := chgsOf E ids
  ⟨buildMap (fun i => E.ops[i]?) ids, buildMap (fun c => some (keepSet cs (E.anc.getD c {}))) cs⟩

theorem chg_mem {E : Env} {ids : List Nat} {i : Nat} {a : COp} (hi : i ∈ ids) (ha : E.ops[i]? = some a) :
    a.chg ∈ chgsOf E ids :=
  (mem_dedupN _ _ _).2 ⟨List.mem_map.2 ⟨a, List.mem_filterMap.2 ⟨i, hi, ha⟩, rfl⟩, Std.TreeSet.contains_emptyc⟩

/-- **The restricted environment agrees on the ids**, when every op is filed under its id. -/
theorem restrict_agree {E : Env} (hid : ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i) (ids : List Nat) :
    Agree (· ∈ ids) E (E.restrict ids) where
  ops i hi := (buildMap_mem _ hi).symm
  ids i o hi ho := (hid i o ho) ▸ hi
  hb i j a b hi hj ha hb := by
    have hca := chg_mem hi ha
    have hcb := chg_mem hj hb
    unfold Env.hb Env.restrict
    simp only
    rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?, buildMap_mem _ hcb]
    simp only [Option.getD_some, keepSet_contains, List.contains_iff_mem.2 hca, Bool.true_and,
      Std.HashMap.getD_eq_getD_getElem?]

/-! ## Every op of a loaded state is filed under its id -/

/-- Each op is filed under its own id. -/
def EnvIds (E : Env) : Prop := ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i

theorem addOps_ids_go (c : Nat) : ∀ (ops : List (Nat × Raw)) (m : Std.HashMap Nat COp) (k : Nat),
    (∀ (i : Nat) (o : COp), m[i]? = some o → o.id = i) →
    ∀ (i : Nat) (o : COp),
      (ops.foldl (fun (m, i) (id, raw) => (m.insert id (⟨id, raw, c, i⟩ : COp), i + 1)) (m, k)).1[i]? = some o →
      o.id = i
  | [], _, _, h => h
  | (id, raw) :: ops, m, k, h => by
    simp only [List.foldl_cons]
    apply addOps_ids_go c ops
    intro i o ho
    rw [Std.HashMap.getElem?_insert] at ho
    split at ho
    · next e => cases ho; simpa using e
    · exact h i o ho

theorem addOps_ids {E : Env} (h : EnvIds E) (c : Nat) (ops : List (Nat × Raw)) : EnvIds (E.addOps c ops).1 := by
  unfold Env.addOps
  exact addOps_ids_go c ops E.ops 0 h

theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (hf : ∀ a b, P a → P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_inv P f hf l (f a b) (hf a b h)

theorem submit_ids {st st' : FState} {o : CObj} (h : EnvIds st.env) (hs : st.submit o = some st') :
    EnvIds st'.env := by
  unfold FState.submit at hs
  split at hs
  · cases hs
  · simp only [Option.some.injEq] at hs
    subst hs
    apply foldl_inv (fun x : Env × List (Path × List Nat) => EnvIds x.1)
    · intro x p hx
      obtain ⟨E, acc⟩ := x
      simp only at hx ⊢
      exact addOps_ids hx _ _
    · exact h

theorem land_env {st st' : FState} {c : ChangeId} (hs : st.land c = some st') : st'.env = st.env := by
  unfold FState.land at hs
  cases ho : st.changes[c]? with
  | none => simp [ho] at hs
  | some o =>
    simp [ho] at hs
    obtain ⟨-, -, rfl⟩ := hs
    rfl

theorem replay_ids {st st' : FState} {r : Record Cli.Hash} (h : EnvIds st.env) (hr : FState.replay st r = .ok st') :
    EnvIds st'.env := by
  cases r with
  | submit hh =>
    unfold FState.replay at hr
    cases hg : FObjs.getObj cobjC st.objs hh with
    | none => simp [hg] at hr
    | some o =>
      simp only [hg] at hr
      cases hs : FState.submit o st with
      | none => simp [hs] at hr
      | some s1 => simp only [hs] at hr; cases hr; show EnvIds s1.env; exact submit_ids h hs
  | land c =>
    simp only [FState.replay] at hr
    cases hl : FState.land c st with
    | none => simp [hl] at hr
    | some s1 => simp only [hl] at hr; cases hr; show EnvIds s1.env; rw [land_env hl]; exact h

theorem replays_ids : ∀ (rs : List (Record Cli.Hash)) {st st' : FState}, EnvIds st.env →
    rs.foldlM FState.replay st = .ok st' → EnvIds st'.env
  | [], _, _, h, hr => by cases hr; exact h
  | r :: rs, st, st', h, hr => by
    simp only [List.foldlM_cons] at hr
    cases h1 : FState.replay st r with
    | error e => rw [h1] at hr; cases hr
    | ok s => rw [h1] at hr; exact replays_ids rs (replay_ids h h1) hr

/-- **A loaded state files each op under its id.** -/
theorem load_ids {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) : EnvIds st.env := by
  obtain ⟨os, rs, -, -, -, hf⟩ := load_ok h
  refine replays_ids rs ?_ hf
  intro i o ho
  have e : ((default : FState).env.ops)[i]? = none := Std.HashMap.getElem?_empty
  simp only at ho
  rw [e] at ho; cases ho

/-- **On a loaded state, a key's graph needs only its own ops' environment.** -/
theorem apply_restrict {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (ids : List Nat) :
    FL.apply st.env ids FL.empty = FL.apply (st.env.restrict ids) ids FL.empty ∧
    FL.flatten st.env (FL.apply st.env ids FL.empty) =
      FL.flatten (st.env.restrict ids) (FL.apply (st.env.restrict ids) ids FL.empty) := by
  have A := restrict_agree (load_ids h) ids
  obtain ⟨e, hinv⟩ := apply_agree A ids (fun _ hi => hi) (empty_inv _)
  refine ⟨e, ?_⟩
  rw [flatten_agree A hinv, e]

/-! ## The head at a key, from its own ids (C27-S3 step 2)

On a store built by mochi commands (`FState.Inv`, `twin_inv`), the head's graph
at a key is canonical (`headOK`): its own ids applied to the empty graph. So it
is rebuilt exactly from that list of ids under the key's restricted
environment (`head_restrict`): a daemon holding each key's id list (as the
checkpoint does, `Ckpt.head`) and its writers' ops builds the key's graph and
lines without the store's environment. -/

theorem head_restrict {st : FState} (I : st.Inv) {k : String} {ks : List String} :
    let ids := (st.head.get (k :: ks)).asLines.ops
    (st.head.get (k :: ks)).asLines = FL.apply (st.env.restrict ids) ids FL.empty ∧
    FL.flatten st.env (st.head.get (k :: ks)).asLines =
      FL.flatten (st.env.restrict ids) (FL.apply (st.env.restrict ids) ids FL.empty) := by
  intro ids
  have hc : (st.head.get (k :: ks)).asLines = FL.apply st.env ids FL.empty := (I.headOK (k :: ks)).1
  have A := restrict_agree I.envWF ids
  obtain ⟨e, hinv⟩ := apply_agree A ids (fun _ hi => hi) (empty_inv _)
  refine ⟨hc.trans e, ?_⟩
  rw [hc, flatten_agree A hinv, e]

end Mochi.Impl.Fast.KeyEnv
