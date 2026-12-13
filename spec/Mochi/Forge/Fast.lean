import Mochi.Impl.Agent.Expand
import Mochi.Forge.Thin
import Mochi.Impl.Agent.Backend
import Mochi.Impl.Fast.CkptRefine

/-!
# The forge, fast: an owner index, one load, and the checkpoint

`Forge/Api.lean` defines what `mochi forge` answers. This file computes the
same answers fast (dogfooding: Mochi's own repository is one change of about
75,000 edits, and each query took minutes):

* **Expansion.** The source is read off the fast store with `srcOfF`, whose
  expansion of compact changes is linear (`Agent/Expand.lean`;
  `srcOfF_eq`: it is `Src.ofF`). Serving reads the thin source `srcOfT`,
  which builds no op's past, since no query reads one (`Forge/Thin.lean`,
  `answer_srcOfT`), and builds the owner index only for the queries that
  use it (`usesIx`).
* **Owner index.** `ownerIx src` maps (key, line id) to the first landed
  change that inserted it: derived data, a function of the store and `main`
  (index = f(log), as C9's). `ownerIx_get`: a lookup is `Repo.owner`, so
  `blameIx` is `Repo.blame` (`blameIx_eq`) and `answerIx` is `Api.answer`
  (`answerIx_eq`). Blame becomes one map lookup per line, not a scan of every
  change.
* **One load.** `forge bundle` (`Api.Query.bundle`) answers changes, files,
  conflicts and every live file's blame from one load.
* **The checkpoint.** `serveC` loads through the checkpoint path (`loadC`,
  falling back to the full replay when there is no usable checkpoint). On
  files `mochi` produced (`CReach`), it prints exactly what `Api.serve`
  prints on the objects and log (`serveC_eq`): the checkpointed state reads
  as the same source (`srcOfF_ckRel`).
-/

namespace Mochi.Forge.Fast

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Repo Mochi.Forge.Wire Mochi.Forge.Api
open Mochi.Impl.Agent (srcOfF storeOfF expandF)

/-! ## The owner index -/

/-- The (key, line id) pairs a change inserts. -/
def insKeys (c : Change R) : List (Path × Nat) :=
  (Agent.keys c).flatMap fun p => (lopsAt c p).filterMap fun o => if isIns o then some (p, o.id) else none

abbrev OwnerIx := Std.HashMap (Path × Nat) (Change R)

def addOwner (m : OwnerIx) (c : Change R) : OwnerIx :=
  (insKeys c).foldl (fun m k => if m.contains k then m else m.insert k c) m

/-- The first landed change inserting each line. -/
def ownerIx (src : Src) : OwnerIx := src.landed.foldl addOwner ∅

theorem writes_of_lopsAt {c : Change R} {p : Path} {o : Lines.Op} (h : o ∈ lopsAt c p) : p ∈ c.writes := by
  cases p with
  | nil => cases h
  | cons k ks => exact Change.writes_of_opsAt h

theorem mem_insKeys {c : Change R} {p : Path} {x : Nat} : (p, x) ∈ insKeys c ↔ insertsB c p x = true := by
  unfold insKeys insertsB
  simp only [List.mem_flatMap, List.mem_filterMap, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, -, o, ho, h⟩
    split at h
    · next hi =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨o, ho, rfl, hi⟩
    · cases h
  · rintro ⟨o, ho, rfl, hi⟩
    exact ⟨p, Agent.mem_keys.2 (writes_of_lopsAt ho), o, ho, by simp [hi]⟩

theorem addOwner_get (m : OwnerIx) (c : Change R) (k : Path × Nat) :
    (addOwner m c)[k]? = (m[k]?).or (if k ∈ insKeys c then some c else none) := by
  unfold addOwner
  generalize insKeys c = ks
  induction ks generalizing m with
  | nil => simp
  | cons k' ks ih =>
    rw [List.foldl_cons, ih]
    by_cases hc : m.contains k' = true
    · rw [if_pos hc]
      by_cases hk : k = k'
      · subst hk
        rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc
        simp [hv]
      · simp [List.mem_cons, hk]
    · rw [if_neg hc]
      rw [Std.HashMap.getElem?_insert]
      by_cases hk : k' = k
      · subst hk
        have : m[k']? = none := by
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hc; simpa using hc
        simp [this]
      · have hb : (k' == k) = false := by simpa using hk
        simp [hb, List.mem_cons, Ne.symm hk]

theorem fold_get (L : List (Change R)) (k : Path × Nat) :
    (L.foldl addOwner ∅)[k]? = L.find? fun c => decide (k ∈ insKeys c) := by
  suffices h : ∀ (m : OwnerIx), (L.foldl addOwner m)[k]? = (m[k]?).or (L.find? fun c => decide (k ∈ insKeys c)) by
    rw [h]; simp
  induction L with
  | nil => intro m; simp
  | cons c L ih =>
    intro m
    rw [List.foldl_cons, ih, addOwner_get, List.find?_cons]
    by_cases hk : k ∈ insKeys c
    · simp only [hk, ↓reduceIte, decide_true]
      cases m[k]? <;> rfl
    · simp only [hk, ↓reduceIte, decide_false]
      cases m[k]? <;> rfl

/-- **A lookup in the owner index is `Repo.owner`.** -/
theorem ownerIx_get (src : Src) (p : Path) (x : Nat) : (ownerIx src)[(p, x)]? = owner src p x := by
  unfold ownerIx owner
  rw [fold_get]
  congr 1
  funext c
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_insKeys]

/-! ## Answers with the index -/

def blameIx (src : Src) (ix : OwnerIx) (f : Nat) : Option (List Hunk) := do
  let d ← src.doc f
  let owned ← d.mapM fun x => ix[(fileKey f, x)]?.map (x, ·)
  pure (group owned)

theorem blameIx_eq (src : Src) (f : Nat) : blameIx src (ownerIx src) f = blame src f := by
  unfold blameIx blame
  simp only [ownerIx_get]

def blamesIx (src : Src) (ix : OwnerIx) : List (String × Nat × Option (List HunkOut)) :=
  ((files src).getD []).map fun (f, p) => (pathStr p, f, (blameIx src ix f).map (·.map (hunkOut src.text)))

/-- Search with the index: one lookup per matching line, not a scan of every
landed change (`searchIx_eq`). -/
def searchIx (src : Src) (ix : OwnerIx) (n : String) : List Views.Hit :=
  Views.searchLines src (fun p x => ix[(p, x)]?) n

def answerIx (src : Src) (ix : OwnerIx) : Query → Answer
  | .blame q => match resolve src q with
    | none => .noFile q
    | some f => .blame q f ((blameIx src ix f).map (·.map (hunkOut src.text)))
  | .bundle => .bundle (changes src) (filesOut src) (conflictsOut src) (blamesIx src ix) (dirsOut src)
  | .search n => .search n (Views.searchPaths src n) ((searchIx src ix n).map (hitOut src))
  | q => answer src q

/-- The index, as the owner function the queries take. -/
theorem ownerIx_fun (src : Src) : (fun (p : Path) (x : Nat) => (ownerIx src)[(p, x)]?) = owner src := by
  funext p x; exact ownerIx_get src p x

theorem searchIx_eq (src : Src) (n : String) :
    searchIx src (ownerIx src) n = Views.searchLines src (owner src) n := by
  unfold searchIx; rw [ownerIx_fun]

/-- **The fast answers are the forge's answers.** -/
theorem answerIx_eq (src : Src) (q : Query) : answerIx src (ownerIx src) q = answer src q := by
  cases q <;> simp [answerIx, answer, blameIx_eq, blamesIx, blamesOut, searchIx_eq] <;> rfl

/-! ## Serving -/

/-- The queries that read the owner index; the others are answered without
building it (`answerIx_eq`). -/
def usesIx : Query → Bool
  | .blame _ | .bundle | .search _ => true
  | _ => false

/-- What `mochi forge` prints for a loaded state. The source is the thin one
(`Thin.srcOfT`): no op's past is built, since no query reads it
(`Thin.answer_srcOfT`). -/
def serveSt (q : Query) (st : FState) : List Action :=
  let src := Thin.srcOfT st
  [say (encode (if usesIx q then answerIx src (ownerIx src) q else answer src q) ++ "\n")]

/-! ## A main with no flattening has no answer to give (C27-R-forge-files-null)

`answer` is total, so every query gets a value even when `main`'s tree has no
flattening -- and the values it then gives are indistinguishable from real ones.
Measured on head, 2026-12-13, with one tree conflict on `main` (699's shape):
`files` answers `null`, `conflicts` and `raws` answer `[]`, `tree` answers null
entries, `histories` one empty entry, `history p` an empty history, and
`blame p` and `raw p` answer `noFile` for a path that IS on main -- every one
of them with **exit 0**. So a consumer that checks the exit code, or that reads
`[]` as "nothing to do", is silently wrong for as long as the conflict is open;
on 2026-12-13 that was hours. `changes` and `change i` do not read the tree and
answer the same either way.

`answer` and `serveSt` are what the forge's equalities are stated about
(`answer_files`, `answer_conflicts`, `serveSt_eq`, `serveF_eq`, `serveC_eq`), so
none of them moves: `serveStE` is a new function that is `serveSt` wherever
`main` flattens (`serveStE_eq_serveSt`) and an error where it does not
(`serveStE_err`). The answers that are legitimately empty -- `conflicts` on a
main whose re-created inode is no longer in its tree (`Repo.mem_conflicts`,
`conflicts_nil`) -- flatten, so they are unaffected, and the error is a
different action from any answer, so it cannot be read as one
(`serveStE_ne_of_files_nil`).
-/

/-- The queries whose answer is read off `main`'s flattened tree. -/
def needsTree : Query → Bool
  | .changes | .change _ => false
  | _ => true

/-- What a query that needs the tree answers when `main` has no flattening. -/
def noTreeMsg : String :=
  "error: main's tree has no flattening, so this cannot be answered: a path has two " ++
    "entries, a file has no single place, or a removed directory still has live files " ++
    "under it (`mochi conflicts` names them)\n"

/-- `serveSt`, except that a query read off the tree fails when `main` has no
flattening, instead of answering null or empty as if it did. -/
def serveStE (q : Query) (st : FState) : List Action :=
  if needsTree q && (files (Thin.srcOfT st)).isNone then [.err noTreeMsg] else serveSt q st

/-- **Nothing else moves.** Where `main` flattens, or the query does not read the
tree, `serveStE` is `serveSt`, so every answer that is legitimately empty or null
is exactly the answer it was before. -/
theorem serveStE_eq_serveSt (q : Query) (st : FState)
    (h : needsTree q = false ∨ (files (Thin.srcOfT st)).isSome = true) :
    serveStE q st = serveSt q st := by
  unfold serveStE
  rcases h with h | h
  · simp [h]
  · cases hf : files (Thin.srcOfT st) with
    | none => simp [hf] at h
    | some _ => simp [hf]

/-- And a query that needs the tree fails when there is no flattening. -/
theorem serveStE_err (q : Query) (st : FState) (hq : needsTree q = true)
    (hf : files (Thin.srcOfT st) = none) : serveStE q st = [.err noTreeMsg] := by
  simp [serveStE, hq, hf]

/-- The failure is **not** one of the answers: a `main` with no flattening and a
`main` with no files do not reply alike, because the first replies with an error
action and the second with the `files` answer. -/
theorem serveStE_ne_of_files_nil (st su : FState)
    (hst : files (Thin.srcOfT st) = none) (hsu : (files (Thin.srcOfT su)).isSome = true) :
    serveStE .files st ≠ serveStE .files su := by
  rw [serveStE_err .files st rfl hst, serveStE_eq_serveSt .files su (Or.inr hsu)]
  simp [serveSt, say]

/-- With the whole objects file and log: `Api.serve`, fast (`serveF_eq`). -/
def serveF (q : Query) (o l : Bytes) : List Action :=
  match FState.load o l with
  | .error e => [.err (e ++ "\n")]
  | .ok st => serveSt q st

theorem serveSt_eq (q : Query) (st : FState) : serveSt q st = [say (encode (answer (Src.ofF st) q) ++ "\n")] := by
  show [say (encode (if usesIx q then answerIx (Thin.srcOfT st) (ownerIx (Thin.srcOfT st)) q
    else answer (Thin.srcOfT st) q) ++ "\n")] = _
  rw [answerIx_eq, ite_self, Thin.answer_srcOfT]

theorem serveF_eq (q : Query) (o l : Bytes) : serveF q o l = serve q o l := by
  unfold serveF serve
  cases FState.load o l with
  | error e => rfl
  | ok st => exact serveSt_eq q st

/-- Through the checkpoint path: without the objects first; `needObjects` asks
the shell for them (as `shellRun`). -/
def serveC (q : Query) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => (serveSt q st).map .act

/-- What the shell runs for `mochi forge` (as `shellRun`). -/
def shellServe (q : Query) (d : CDisk) : List CAct :=
  match serveC q d.head d.log none with
  | [.needObjects] => serveC q d.head d.log (some d.objs)
  | acts => acts

/-- `serveC` through the same guard (`serveCE_eq_serveC` where `main` flattens). -/
def serveCE (q : Query) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => (serveStE q st).map .act

theorem serveCE_eq_serveC (q : Query) (ck log : Bytes) (objs : Option Bytes)
    (h : ∀ st t u, loadC ck log objs = .ok st t u →
      needsTree q = false ∨ (files (Thin.srcOfT st)).isSome = true) :
    serveCE q ck log objs = serveC q ck log objs := by
  unfold serveCE serveC
  split
  · rfl
  · rfl
  · next st t u he => rw [serveStE_eq_serveSt q st (h st t u he)]

/-! ### A checkpointed state reads as the same source -/

theorem expandF_strip (st : FState) (o : CObj) : expandF st (CObj.strip o) = expandF st o := rfl

theorem base_ckRel {A B : FState} (R : FState.CkRel A B) (c : ChangeId) : A.base c = B.base c := by
  funext p
  cases p with
  | nil => simp only [FState.base, R.env, R.treeIds]
  | cons k ks => simp only [FState.base, R.env, FState.lineIds, R.lineOps]

theorem storeOfF_ckRel {A B : FState} (R : FState.CkRel A B) : storeOfF A = storeOfF B := by
  unfold storeOfF
  rw [R.storeOrder]
  congr 1
  funext c
  have h := R.changes c
  cases ha : A.changes[c]? <;> cases hb : B.changes[c]? <;> rw [ha, hb] at h <;> simp at h
  · rfl
  · next oa ob =>
    simp only [Option.map_some]
    rw [← expandF_strip, h, expandF_strip]
    unfold expandF
    rw [base_ckRel R]

theorem srcOfF_ckRel {A B : FState} (R : FState.CkRel A B) : srcOfF A = srcOfF B := by
  unfold srcOfF
  rw [storeOfF_ckRel R, R.main, R.env]
  congr 1
  · funext f; rw [(R.head (fileKey f)).2.2]
  · rw [(R.head treePath).1]
  · funext x; rw [R.texts x]

theorem serveSt_ckRel {A B : FState} (R : FState.CkRel A B) (q : Query) : serveSt q A = serveSt q B := by
  unfold serveSt; rw [Thin.srcOfT_eq, Thin.srcOfT_eq, srcOfF_ckRel R]

/-- **The checkpoint never changes what `mochi forge` prints.** On files
`mochi` produced, the shell's checkpointed run prints exactly `Api.serve` of
the objects and log. -/
theorem serveC_eq {d : CDisk} {hs : List Bytes} (h : CReach d hs) (q : Query) :
    cacts (shellServe q d) = serve q d.objs d.log := by
  obtain ⟨B, G, H⟩ := creach_cinv h
  have Hd := H d.head (List.mem_cons_self ..)
  have hB : serve q d.objs d.log = serveSt q B := by
    rw [← serveF_eq]; unfold serveF; rw [G.load]
  rw [hB]
  have key : ∀ ob, (ob = none ∨ ob = some d.objs) →
      (loadC d.head d.log ob = .needObjects ∧ ob = none) ∨
        ∃ A p, loadC d.head d.log ob = .ok A d.objs.length p ∧ FState.CkRel A B := by
    intro ob hob
    rcases load_cases G Hd .log ob hob with h1 | ⟨A, p, h2, R, -⟩
    · exact .inl h1
    · exact .inr ⟨A, p, by simpa [needsFull] using h2, R⟩
  have act : ∀ A, FState.CkRel A B → cacts ((serveSt q A).map CAct.act) = serveSt q B := by
    intro A R
    rw [serveSt_ckRel R]
    unfold cacts
    rw [List.filterMap_map]
    induction serveSt q B with
    | nil => rfl
    | cons a l ih => simp [ih]
  unfold shellServe
  rcases key none (.inl rfl) with ⟨h1, -⟩ | ⟨A, p, h1, R⟩
  · simp only [serveC, h1]
    rcases key (some d.objs) (.inr rfl) with ⟨-, h2⟩ | ⟨A, p, h2, R⟩
    · cases h2
    · simp only [h2]; exact act A R
  · simp only [serveC, h1]
    split
    · next he => simp [serveSt] at he
    · exact act A R

end Mochi.Forge.Fast
