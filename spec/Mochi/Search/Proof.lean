import Mochi.Search.Cli
import Mochi.Search.Proof.Prov
import Mochi.Search.Proof.Decls
import Mochi.Impl.Fast.CliRefine
import Mochi.Impl.Proof.CliIO

/-!
# Search: the index is a function of the log, and every query is its spec

**Index = f(log)** (G7).

* `index_eq_f_log`: the index of a repository is `Index.build` of the
  source `Cli.load` replays from its two files.
* `loadIx_eq`: the provenance index maintained record by record while the
  log is replayed (what a server or a checkpoint keeps) is the one built from
  scratch from the loaded log.
* `search_twin`: on twin repositories (`Fast.TwinInv`), `mochi search`
  answers from exactly that index: the fast source it reads is the reference
  source.

**Queries** (`ix = Index.build src`):

* `who_eq`, `who_loaded`: with unique change ids (true of every loaded state,
  `changesOf_nodup`), `ix.who x` is the first change in log order that
  inserted line `x`, with its provenance; `who_sound`, `who_complete`,
  `who_unique` (with unique line ids it is *the* change);
* `blame_eq`: every line of a head file, with `who`;
* `mem_defs`, `mem_uses`, `mem_usedBy`, `mem_deps`, `mem_dependents`,
  `mem_sorries`, `mem_sorryDeps`: membership is exactly `Matches`, `Uses`,
  `DependsOn` and `HasSorry`;
* `mem_declDiff_added`, `mem_declDiff_removed`: `declDiff` is `Added`.
-/

namespace Mochi.Search

open Mochi.Impl Mochi.Impl.Cli

/-! ## Provenance -/

theorem who_fst (cs : List ChangeRec) (x : Nat) :
    ((ProvIx.build cs).who x).map (·.1) = (cs.find? (x ∈ ·.ins)).map (·.id) := by
  rw [who_build]
  cases h : cs.find? (x ∈ ·.ins) with
  | none => rfl
  | some c =>
    obtain ⟨c', h', _⟩ := find?_id_of_mem (List.mem_of_find?_eq_some h)
    simp [h']

theorem who_eq {src : Source} (hid : (src.changes.map (·.id)).Nodup) (x : Nat) :
    (Index.build src).who x = (firstProducer src x).map fun c => (c.id, c.info) := by
  show (ProvIx.build src.changes).who x = _
  rw [who_build]
  unfold firstProducer
  cases h : src.changes.find? (x ∈ ·.ins) with
  | none => rfl
  | some c => simp [find?_id_nodup hid (List.mem_of_find?_eq_some h)]

theorem who_sound {src : Source} (hid : (src.changes.map (·.id)).Nodup) {x : Nat} {i : ChangeId} {m : Meta}
    (h : (Index.build src).who x = some (i, m)) : ∃ c, Produced src x c ∧ c.id = i ∧ c.info = m := by
  rw [who_eq hid] at h
  unfold firstProducer at h
  cases hf : src.changes.find? (x ∈ ·.ins) with
  | none => rw [hf] at h; cases h
  | some c =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have hx := List.find?_some hf
    exact ⟨c, ⟨List.mem_of_find?_eq_some hf, by simpa using hx⟩, h.1, h.2⟩

theorem who_complete {src : Source} (hid : (src.changes.map (·.id)).Nodup) {x : Nat} {c : ChangeRec}
    (h : Produced src x c) : ((Index.build src).who x).isSome := by
  rw [who_eq hid]
  unfold firstProducer
  have : (src.changes.find? (x ∈ ·.ins)).isSome := List.find?_isSome.2 ⟨c, h.1, by simpa using h.2⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 this
  simp [hc']

theorem who_unique {src : Source} (hid : (src.changes.map (·.id)).Nodup) (hu : UniqueIns src)
    {x : Nat} {c : ChangeRec} : Produced src x c ↔ (Index.build src).who x = some (c.id, c.info) ∧ c ∈ src.changes := by
  constructor
  · intro h
    rw [who_eq hid]
    unfold firstProducer
    have hs : (src.changes.find? (x ∈ ·.ins)).isSome := List.find?_isSome.2 ⟨c, h.1, by simpa using h.2⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    have := hu c' (List.mem_of_find?_eq_some hc') c h.1 x (by simpa using List.find?_some hc') h.2
    subst this
    exact ⟨by simp [hc'], h.1⟩
  · rintro ⟨h, hc⟩
    obtain ⟨c', hp, hi, hm⟩ := who_sound hid h
    have : c' = c := eq_of_id_eq hid hp.1 hc hi
    subst this
    exact hp

theorem blame_eq (src : Source) (p : List String) :
    (Index.build src).blame p = (fileAt src p).map fun f => f.2.map fun (x, t) => (x, t, (Index.build src).who x) := by
  rfl

/-! ## Declarations -/

theorem decl_eq (src : Source) (i : Nat) : (Index.build src).decl i = src.decls[i]? := by
  exact build_decl_get src i

theorem mem_defs (src : Source) (q : Name) (i : Nat) :
    i ∈ (Index.build src).defs q ↔ ∃ d, src.decls[i]? = some d ∧ Matches q d := by
  show i ∈ Index.candidatesIn src.decls.toArray (groupByLast src.decls.toArray) q _ ↔ _
  rw [mem_candidatesIn, List.getElem?_toArray]
  constructor
  · rintro ⟨e, he, _, hm⟩; exact ⟨e, he, of_decide_eq_true hm⟩
  · rintro ⟨e, he, hm⟩; exact ⟨e, he, lastComp_of_refersTo hm, decide_eq_true hm⟩

theorem mem_uses (src : Source) (i j : Nat) : j ∈ (Index.build src).uses i ↔ Uses src i j := by
  exact uses_iff src i j

theorem mem_usedBy (src : Source) (i j : Nat) : i ∈ (Index.build src).usedBy j ↔ Uses src i j := by
  exact usedBy_iff src i j

theorem mem_deps (src : Source) (i j : Nat) : j ∈ (Index.build src).deps i ↔ DependsOn src i j := by
  exact deps_iff src i j

theorem mem_dependents (src : Source) (i j : Nat) :
    i ∈ (Index.build src).dependents j ↔ DependsOn src i j := by
  exact dependents_iff src i j

theorem mem_sorries (src : Source) (i : Nat) :
    i ∈ (Index.build src).sorries ↔ ∃ d, src.decls[i]? = some d ∧ HasSorry d := by
  unfold Index.sorries
  rw [List.mem_filter, List.mem_range, hasSorry_iff, build_decls]
  constructor
  · exact fun h => h.2
  · rintro ⟨d, hd, hs⟩
    exact ⟨by simpa using (List.getElem?_eq_some_iff.1 hd).1, d, hd, hs⟩

theorem mem_sorryDeps (src : Source) (i j : Nat) :
    j ∈ (Index.build src).sorryDeps i ↔ DependsOn src i j ∧ ∃ d, src.decls[j]? = some d ∧ HasSorry d := by
  unfold Index.sorryDeps
  rw [List.mem_filter, deps_iff, hasSorry_iff]

theorem mem_declIdsIx (src : Source) (q : Name) (x : Nat) :
    x ∈ (Index.build src).declIdsIx q ↔ x ∈ declIds src q := by
  unfold Index.declIdsIx declIds
  simp only [List.mem_flatMap, mem_defs, List.mem_filter, decide_eq_true_eq, build_decl_get]
  constructor
  · rintro ⟨i, ⟨d, hd, hm⟩, hx⟩
    rw [hd] at hx
    exact ⟨d, ⟨List.mem_of_getElem? hd, hm⟩, hx⟩
  · rintro ⟨d, ⟨hd, hm⟩, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
    exact ⟨i, ⟨d, hi, hm⟩, by rw [hi]; exact hx⟩

theorem mem_declDiff_added (a b : Source) (q : Name) (x : Nat) :
    x ∈ (Index.declDiff (Index.build a) (Index.build b) q).1 ↔ Added a b q x := by
  unfold Index.declDiff Added
  simp [mem_declIdsIx]

theorem mem_declDiff_removed (a b : Source) (q : Name) (x : Nat) :
    x ∈ (Index.declDiff (Index.build a) (Index.build b) q).2 ↔ Added b a q x := by
  unfold Index.declDiff Added
  simp [mem_declIdsIx]

/-! ## Index = f(log) -/

/-- The index of a repository, from the bytes of its two files. -/
def indexOf (objBytes logBytes : Bytes) : Except String Index :=
  (Cli.load objBytes logBytes).map (Index.build ∘ Source.ofState)

theorem index_eq_f_log (objBytes logBytes : Bytes) :
    indexOf objBytes logBytes = (Cli.load objBytes logBytes).map fun st => Index.build (Source.ofState st) :=
  rfl

/-- Replay one record, keeping the provenance index up to date. -/
def replayIx (p : Cli.State × ProvIx) (r : Record Cli.Hash) : Except String (Cli.State × ProvIx) := do
  let st ← replay p.1 r
  match r with
  | .submit h => match ObjStore.getObj changeObjC p.1.objs h with
    | some o => pure (st, p.2.add (ChangeRec.ofChange o.change))
    | none => pure (st, p.2)
  | .land _ => pure (st, p.2)

/-- `Cli.load`, keeping the provenance index up to date. -/
def loadIx (objBytes logBytes : Bytes) : Except String (Cli.State × ProvIx) := do
  let (objs, otail) := readFrames objBytes
  unless otail.isEmpty do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (ObjStore.put objHash b s).map (·.2)) ObjStore.empty
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes logBytes
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM replayIx ({ State.empty with objs := os }, {})


theorem submit_store {s s' : EStore} {c : Change repoRegistry} (h : s.submit c = some s') :
    s'.repo.store = s.repo.store ++ [c] ∧ c.id ∉ s.repo.store.map (·.id) := by
  unfold EStore.submit at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, by assumption⟩

theorem land_store {s s' : EStore} {i : ChangeId} (h : s.land i = some s') :
    s'.repo.store = s.repo.store := by
  unfold EStore.land at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem build_snoc (cs : List ChangeRec) (c : ChangeRec) :
    ProvIx.build (cs ++ [c]) = (ProvIx.build cs).add c := by
  simp [ProvIx.build, List.foldl_append]

/-- One replayed record: what it does to the changes. -/
theorem replay_changes {st st' : State} {r : Record Cli.Hash} (h : replay st r = .ok st') :
    (∃ hh o, r = .submit hh ∧ ObjStore.getObj changeObjC st.objs hh = some o ∧
      changesOf st' = changesOf st ++ [ChangeRec.ofChange o.change] ∧
      o.change.id ∉ st.store.repo.store.map (·.id) ∧
      st'.store.repo.store = st.store.repo.store ++ [o.change]) ∨
    ((∃ c, r = .land c) ∧ st'.store.repo.store = st.store.repo.store) := by
  cases r with
  | submit hh =>
    left
    unfold replay at h
    cases ho : ObjStore.getObj changeObjC st.objs hh with
    | none => simp [ho, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some o =>
      cases hs : st.store.submit o.change with
      | none => simp [ho, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | some s =>
        simp only [ho, hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := submit_store hs
        refine ⟨hh, o, rfl, ho, ?_, h2, h1⟩
        simp [changesOf, h1]
  | land c =>
    right
    unfold replay at h
    cases hs : st.store.land c with
    | none => simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some s =>
      simp only [hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨⟨c, rfl⟩, land_store hs⟩

theorem foldlM_replayIx : ∀ (rs : List (Record Cli.Hash)) (st : State),
    rs.foldlM replayIx (st, ProvIx.build (changesOf st)) =
      (rs.foldlM replay st).map fun st' => (st', ProvIx.build (changesOf st'))
  | [], st => rfl
  | r :: rs, st => by
    simp only [List.foldlM_cons]
    cases hr : replay st r with
    | error e =>
      simp [replayIx, hr, bind, Except.bind, Except.map]
    | ok st1 =>
      have key : replayIx (st, ProvIx.build (changesOf st)) r = .ok (st1, ProvIx.build (changesOf st1)) := by
        rcases replay_changes hr with ⟨hh, o, rfl, ho, hc, _, _⟩ | ⟨⟨c, rfl⟩, hs⟩
        · simp [replayIx, hr, ho, hc, build_snoc, bind, Except.bind, pure, Except.pure]
        · have : changesOf st1 = changesOf st := by simp [changesOf, hs]
          simp [replayIx, hr, this, bind, Except.bind, pure, Except.pure]
      simp only [bind, Except.bind, key]
      exact foldlM_replayIx rs st1

theorem foldlM_replay_nodup : ∀ (rs : List (Record Cli.Hash)) (st st' : State),
    (st.store.repo.store.map (·.id)).Nodup → rs.foldlM replay st = .ok st' →
      (st'.store.repo.store.map (·.id)).Nodup
  | [], st, st', hn, h => by cases h; exact hn
  | r :: rs, st, st', hn, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : replay st r with
    | error e => rw [hr] at h; cases h
    | ok st1 =>
      rw [hr] at h
      refine foldlM_replay_nodup rs st1 st' ?_ h
      rcases replay_changes hr with ⟨_, o, _, _, _, hni, hs⟩ | ⟨_, hs⟩
      · rw [hs, List.map_append, List.nodup_append]
        refine ⟨hn, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        exact fun e => hni (e ▸ ha)
      · rw [hs]; exact hn

theorem loadIx_eq (objBytes logBytes : Bytes) :
    loadIx objBytes logBytes = (Cli.load objBytes logBytes).map fun st => (st, ProvIx.build (changesOf st)) := by
  unfold loadIx Cli.load
  rcases readFrames objBytes with ⟨ps, t⟩
  rcases readRecords Codec.bytes logBytes with ⟨ors, ok⟩
  simp only [bind, Except.bind, pure, Except.pure]
  cases t with
  | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw, Except.map]
  | nil =>
    simp only [List.isEmpty_nil, ite_true]
    cases ps.foldlM (fun s b => (ObjStore.put objHash b s).map (·.2)) ObjStore.empty with
    | none => simp [throw, throwThe, MonadExceptOf.throw, Except.map]
    | some os =>
      simp only
      cases ok with
      | false => simp [throw, throwThe, MonadExceptOf.throw, Except.map]
      | true =>
        cases ors with
        | none => simp [throw, throwThe, MonadExceptOf.throw, Except.map]
        | some rs =>
          simp only [ite_true]
          exact foldlM_replayIx rs _

/-- Change ids are unique in every loaded state (`submit` refuses a duplicate). -/
theorem changesOf_nodup {objBytes logBytes : Bytes} {st : Cli.State}
    (h : Cli.load objBytes logBytes = .ok st) : ((changesOf st).map (·.id)).Nodup := by
  obtain ⟨_, rs, _, _, _, h4⟩ := load_ok h
  unfold changesOf
  rw [List.map_map]
  exact foldlM_replay_nodup rs _ st (by simp [State.empty, EStore.init]) h4


/-! ### The fast source is the reference source -/

def insIdsE (l : List (Edit repoRegistry)) : List Nat :=
  l.flatMap fun e => match e with
    | ⟨_ :: _, o⟩ => match Lines.Op.raw o with
      | .ins _ _ => [Lines.Op.id o]
      | .del _ => []
    | ⟨[], _⟩ => []

def cIns (l : List Fast.CEdit) : List Nat :=
  l.flatMap fun e => match e with
    | .line _ _ i (.ins _ _) => [i]
    | _ => []

theorem insIdsE_expandEdits (o : Fast.CObj) (base : Path → List Nat) :
    ∀ (es done : List Fast.CEdit), insIdsE (o.expandEdits base done es) = cIns es
  | [], _ => rfl
  | e :: es, done => by
    simp only [Fast.CObj.expandEdits]
    have ih := insIdsE_expandEdits o base es (done ++ [e])
    unfold insIdsE cIns at *
    rw [List.flatMap_cons, List.flatMap_cons, ih]
    cases e with
    | tree i r => rfl
    | line k ks i r => cases r <;> rfl

theorem ofChange_expand (st : Fast.FState) (o : Fast.CObj) :
    ChangeRec.ofChange (st.expandChange o) = ChangeRec.ofCObj o := by
  show (⟨o.id, o.info, insIdsE (o.expandEdits (st.base o.id) [] o.edits)⟩ : ChangeRec) = ⟨o.id, o.info, cIns o.edits⟩
  rw [insIdsE_expandEdits]

theorem fastChanges_eq {fst : Fast.FState} {s : EStore} (hr : fst.SRel s) {cs : Cli.State} (hcs : cs.store = s) :
    fastChanges fst = changesOf cs := by
  unfold fastChanges changesOf
  rw [hcs, hr.store, List.map_filterMap]
  congr 1
  funext c
  cases fst.changes[c]? with
  | none => rfl
  | some o => simp [ofChange_expand]

theorem fileLines_congr {v w : View} (hg : ∀ p, v.get p = w.get p) (ht : ∀ x, v.texts.lookup x = w.texts.lookup x)
    (f : Tree.Inode) : fileLines v f = fileLines w f := by
  unfold fileLines
  simp only [hg, ht]

theorem headFiles_congr {v w : View} (hg : ∀ p, v.get p = w.get p)
    (ht : ∀ x, v.texts.lookup x = w.texts.lookup x) : headFiles v = headFiles w := by
  unfold headFiles
  simp only [hg, fileLines_congr hg ht]

theorem fastFiles_eq {fst : Fast.FState} (I : fst.Inv) {v : Fast.FView} (hv : v.env = fst.env)
    (hok : ∀ f, fst.FOK (fileKey f) (v.get (fileKey f))) :
    fastFiles v = headFiles (fst.absView v) := by
  have hF : ∀ f, v.fileLines f = fileLines (fst.absView v) f := fun f => I.fileLines_eq hv f (hok f)
  have hT : ((fst.absView v).get treePath).asTree.ops = (v.get treePath).treeOps.toList := rfl
  unfold fastFiles headFiles
  rw [hT]
  simp only [hF]
  rfl

theorem absView_texts (fst : Fast.FState) (v : Fast.FView) (x : Nat) :
    (fst.absView v).texts.lookup x = v.texts[x]?.map (·.toList) := Fast.toList_lookupL _ x

/-- **Provenance on a repository**: in the index of any loaded repository,
`who x` is the first change in log order that inserted line `x`, with the
agent and prompt that produced it. -/
theorem who_loaded {objBytes logBytes : Bytes} {st : Cli.State} (h : Cli.load objBytes logBytes = .ok st)
    (x : Nat) :
    (Index.build (Source.ofState st)).who x =
      ((changesOf st).find? (x ∈ ·.ins)).map fun c => (c.id, c.info) :=
  who_eq (changesOf_nodup h) x

/-- On twin repositories, the fast source at the head and at every landed
change is the reference source. -/
theorem fastSource_twin {fd rd : Disk} (h : Fast.TwinInv fd rd) :
    ∃ fst cs, Fast.FState.load fd.objs fd.log = .ok fst ∧ Cli.load rd.objs rd.log = .ok cs ∧
      fastSource fst fst.headView = Source.ofState cs ∧
      ∀ i, fastSource fst (fst.changeView i) = Source.atChange cs i := by
  obtain ⟨fst, cs, hf, hl, _, I, hr, ht⟩ := h
  refine ⟨fst, cs, hf, hl, ?_, fun i => ?_⟩
  · show (⟨fastChanges fst, fastFiles fst.headView⟩ : Source) = ⟨changesOf cs, headFiles cs.headView⟩
    rw [fastChanges_eq hr rfl, fastFiles_eq I rfl (fun f => I.head_fok (fileKey f))]
    congr 1
    apply headFiles_congr
    · intro p; exact (hr.head p).symm
    · intro x; rw [absView_texts]; show fst.texts[x]?.map (·.toList) = cs.texts.lookup x; rw [ht]
  · show (⟨fastChanges fst, fastFiles (fst.changeView i)⟩ : Source) = ⟨changesOf cs, headFiles (cs.changeView i)⟩
    rw [fastChanges_eq hr rfl, fastFiles_eq I rfl (fun f => I.snap_fok i (fileKey f))]
    congr 1
    apply headFiles_congr
    · intro p; exact (hr.snap i p).symm
    · intro x; rw [absView_texts]; show fst.texts[x]?.map (·.toList) = cs.texts.lookup x; rw [ht]

/-- **`mochi search` answers from the index of the log.** On twin
repositories, every query is answered from `Index.build (Source.ofState cs)`,
`cs` the state the reference `mochi` loads from its files. -/
theorem search_twin {fd rd : Disk} (h : Fast.TwinInv fd rd) (args : List String) (q : Query)
    (hq : parseQuery args = some q) :
    ∃ fst cs, Cli.load rd.objs rd.log = .ok cs ∧
      Search.run args fd.objs fd.log = answer (Index.build (Source.ofState cs)) fst q := by
  obtain ⟨fst, cs, hf, hl, hs, _⟩ := fastSource_twin h
  refine ⟨fst, cs, hl, ?_⟩
  unfold Search.run
  rw [hq, hf]
  simp only [hs]

end Mochi.Search
