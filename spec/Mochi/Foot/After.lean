import Mochi.Foot.Iface

/-!
# C27-S4-P8: the reads after a landing, and at boot without loading

The task, its statement and its test are on the board (`coord/tasks.json`,
C27-S4-P8); the statements are `Iface`'s version 2 (`BootSound`,
`AfterSound`).

## At boot

The daemon boots by loading the store (`FState.loadB`): on Cove that peaks in
the gigabytes, because the loaded state expands every change's ancestors,
snapshots and line graphs. What the daemon needs at boot is the **reads**
(`Rd`), whose per-change, per-key and per-id fields the mapped tables answer
(P1-P3); only `Rd`'s small fields -- the main list, the store order, the next
ids, `headIs` and the log -- have to come from the store itself. The store
still has to be *checked* exactly as loading checks it, so that a daemon that
boots is a daemon whose store loads, and one that refuses says what `mochi`
says today.

* `Small`: the small fields, plus what the checks need (each stored change's
  dependencies, and which changes are on main). All of it is per change, never
  per op or per key: on Cove 16,895 ids.
* `sstep`: one log record on a `Small` -- `FState.replay`'s checks and nothing
  else (`sstep_sim`, `sfold_sim`).
* `bootScan`: `FState.loadB`'s reads of the two files with `sstep` in place of
  `FState.replay`, so the same stores are refused with the same message
  (`bootScan_sim`).
* `bootRd`, `boot_sound : BootSound ...`: the reads at boot, from the scan and
  the mapped reads, with the board's corollaries `agrees_of_bootSound` and
  `ok_of_bootSound`, and `boot_sound_ofState`: `BootSound` is inhabited today.

## After a batch

A landing appends objects and records to the two files, and the mapped tables
are rewritten only afterwards, so between the two the daemon's reads are the
old reads plus what the batch adds.

* `RdX`: the one read `Rd` lacks, an object's bytes by hash. Why `AfterSound`
  cannot be proved without it is in the section below and on the board item.
* `Rd2`: `Rd` and what `submit` derives for a change; from `Rd` alone on a
  store with `FState.Inv` (`Rd2.ofRd`, `ofRd_agrees`).
* `putsF`: the batch's objects over the mapped file, refusing a colliding
  hash as `FObjs.put` does (`putsF_eq`).
* `Rd.envOf`, `applyR`: a key's graph from `Rd.op` and `Rd.anc`, through
  `Env.restrict` and `KeyEnv.apply_agree` (`applyR_eq`); no `FState.Inv`.
* `rland`, `rsubmit`: one record on the reads, each proved to be the record on
  the state (`rland_inv`, `rsubmit_inv`) -- including the landed change's
  snapshot and the new head key by key, each key's writers, and the op table.
* `Rd2.after`, `after_sound : AfterSoundX ...`, with `after_agrees` and
  `after_ofRd`.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-! ## The reads the mapped tables answer

`Rd`'s eight function fields are what P1-P3 read from the mapped files. P8
takes them as a parameter with their equations as hypotheses (the board's
"read functions from P1/P2 may be parameters"), and proves the rest. -/

/-- `Rd` without its small fields: the per-change, per-key and per-id reads. -/
structure Rds where
  obj : ChangeId → Option CObj
  hasObj : Cli.Hash → Bool
  writers : Path → List ChangeId
  head : Path → FRC
  snap : ChangeId → Path → FRC
  op : Nat → Option COp
  anc : Nat → Option NSet
  text : Nat → Option ByteArray
  deriving Inhabited

/-- `Rd.Agrees` on the fields of `Rds`. -/
structure Rds.Agrees (D : Rds) (st : FState) : Prop where
  obj : ∀ i, D.obj i = st.changes[i]?
  hasObj : ∀ h, D.hasObj h = (st.objs.objs.lookup h).isSome
  writers : ∀ p, D.writers p = (writersIx st).getD p []
  head : ∀ p, D.head p = st.head.get p
  snap : ∀ i ∈ st.main.toList, ∀ p, D.snap i p = st.snapAt i p
  op : ∀ x, D.op x = st.env.ops[x]?
  anc : ∀ x, D.anc x = st.env.anc[x]?
  text : ∀ x, D.text x = st.texts[x]?

/-! ## The small state the boot scan keeps -/

/-- What a boot scan keeps: `Rd`'s small fields, and the two per-change facts
`FState.replay` checks a record against -- a stored change's dependencies
(`deps`, which also says whether the change is stored at all) and whether a
change is on main (`mainSet`). -/
structure Small where
  main : Array ChangeId := #[]
  storeOrder : Array ChangeId := #[]
  nextId : Nat := 1
  nextChange : ChangeId := 1
  headIs : Option ChangeId := none
  /-- the log, most recent record first (so a record costs one cell, not a copy
  of the log: on Cove the log is 33,788 records) -/
  logRev : List (Record Cli.Hash) := []
  /-- the dependencies of each stored change -/
  deps : Std.HashMap ChangeId (List ChangeId) := {}
  mainSet : Std.HashSet ChangeId := {}

/-- The reads: the scan's small fields and the mapped reads. -/
def Small.toRd (S : Small) (D : Rds) : Rd where
  main := S.main
  storeOrder := S.storeOrder
  nextId := S.nextId
  nextChange := S.nextChange
  headIs := S.headIs
  log := S.logRev.reverse
  obj := D.obj
  hasObj := D.hasObj
  writers := D.writers
  head := D.head
  snap := D.snap
  op := D.op
  anc := D.anc
  text := D.text

/-- `FState.landHead`'s `headIs`: a linear history is kept when the change
lands on the change the head is, or when it is the first change to land. On
the two small fields `landHead` reads, so the scan and the loaded state
compute it the same way (`landHead_snd`). -/
def headIsOf (main : Array ChangeId) (hi : Option ChangeId) (deps : List ChangeId)
    (i : ChangeId) : Option ChangeId :=
  match deps, hi with
  | [d], some h => if d == h then some i else none
  | [], none => if main.isEmpty then some i else none
  | _, _ => none

/-- `headIsOf` on a small state. -/
def headIsAfter (S : Small) (deps : List ChangeId) (i : ChangeId) : Option ChangeId :=
  headIsOf S.main S.headIs deps i

/-- Decode a whole `ByteArray` with a `BCodec`: the value when it uses every
byte. `FObjs.getObj` decodes `b.toList`, which is 32 bytes of memory per byte
of object (on Cove a change object reaches tens of megabytes); this decodes
the bytes where they are. The same definition as `Disk.decodeB`, which is in
the mapped-file library that the main one does not import. -/
def decB {α : Type} {c : Codec α} (bc : BCodec c) (arr : ByteArray) : Option α :=
  match bc.dec arr 0 with
  | some (a, k) => if k == arr.size then some a else none
  | none => none

theorem decB_eq {α : Type} {c : Codec α} (bc : BCodec c) (arr : ByteArray) :
    decB bc arr = c.decode arr.toList := by
  obtain ⟨h1, h2⟩ := bc.dec_ok arr 0 (Nat.zero_le _)
  rw [List.drop_zero] at h1 h2
  unfold decB Codec.decode
  rw [h1]
  cases hc : c.dec arr.toList with
  | none => rfl
  | some p =>
    obtain ⟨a, r⟩ := p
    have hs : r <:+ arr.toList := h2 _ hc
    have hl : r.length ≤ arr.size := by
      have := hs.length_le
      have e : arr.size = arr.toList.length := by simp [BA.toList_eq]
      omega
    simp only [Option.map_some]
    cases r with
    | nil => simp
    | cons x r =>
      simp only [List.length_cons] at hl ⊢
      have : (arr.size - (r.length + 1) == arr.size) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp [this]

/-- **`FObjs.getObj cobjC`, decoding the object where it is.** -/
def getObjB (s : FObjs) (h : Cli.Hash) : Option CObj := (s.get h).bind (decB cobjB)

theorem getObjB_eq (s : FObjs) (h : Cli.Hash) : getObjB s h = FObjs.getObj cobjC s h := by
  unfold getObjB FObjs.getObj
  cases s.get h with
  | none => rfl
  | some b => exact decB_eq cobjB b

/-- **One log record on the small state**: `FState.replay`'s checks, with
nothing of the change kept but its id and its dependencies. -/
def sstep (os : FObjs) (S : Small) : Record Cli.Hash → Except String Small
  | .submit h => do
    let some o := getObjB os h | throw s!"missing or undecodable object"
    if S.deps.contains o.id then throw s!"duplicate change {o.id}"
    pure { S with
      storeOrder := S.storeOrder.push o.id
      deps := S.deps.insert o.id o.deps
      nextId := ((FState.idsOf o).foldl max (S.nextId - 1)) + 1
      nextChange := max S.nextChange (o.id + 1)
      logRev := .submit h :: S.logRev }
  | .land c => do
    let some ds := S.deps[c]? | throw s!"cannot land change {c}"
    if S.mainSet.contains c then throw s!"cannot land change {c}"
    if !(ds.all S.mainSet.contains) then throw s!"cannot land change {c}"
    pure { S with
      main := S.main.push c
      mainSet := S.mainSet.insert c
      headIs := headIsAfter S ds c
      logRev := .land c :: S.logRev }

/-- **The store scanned as loading scans it**, keeping only the small state:
`FState.loadB`'s reads of the two files, with `sstep` for `FState.replay`. -/
def bootScan (ob lb : ByteArray) : Except String Small := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {}
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM (sstep os) {}

/-- **The reads at boot**: the scan's small fields with the mapped reads. -/
def bootRd (D : Rds) (ob lb : ByteArray) : Except String Rd :=
  (bootScan ob lb).map (Small.toRd · D)

/-! ## The scan is the load -/

/-- The small state stands for the loaded state. -/
structure Sim (S : Small) (st : FState) : Prop where
  main : S.main = st.main
  storeOrder : S.storeOrder = st.storeOrder
  nextId : S.nextId = st.nextId
  nextChange : S.nextChange = st.nextChange
  headIs : S.headIs = st.headIs
  log : S.logRev.reverse = st.log
  deps : ∀ i : ChangeId, S.deps[i]? = (st.changes[i]?).map CObj.deps
  mainSet : ∀ i : ChangeId, S.mainSet.contains i = st.mainSet.contains i

/-- `ReadsFor` on small states: the same error, or a `Sim` pair. -/
def SimE : Except String Small → Except String FState → Prop
  | .ok S, .ok st => Sim S st
  | .error e, .error e' => e = e'
  | _, _ => False

theorem sim_deps_contains {S : Small} {st : FState} (h : Sim S st) (i : ChangeId) :
    S.deps.contains i = st.changes.contains i := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, h.deps i]
  cases st.changes[i]? <;> rfl

/-! ### Landing and submitting, read off their definitions

`FState.land`'s three checks and the state it lands, forward; the reverse
(`land_facts`, `land_none`) is in `Fast/Proof/StoreSimLand.lean`. -/

/-- The state a landing lands. -/
def landState (st : FState) (c : ChangeId) (deps : List ChangeId) : FState :=
  { st with
    main := st.main.push c
    mainSet := st.mainSet.insert c
    snaps := st.snaps.insert c (st.landMap c deps)
    head := (st.landHead c deps (st.landMap c deps)).1
    headIs := (st.landHead c deps (st.landMap c deps)).2 }

theorem land_none_of_changes {st : FState} {c : ChangeId} (hx : st.changes[c]? = none) :
    st.land c = none := by
  unfold FState.land; simp only [hx, bind, Option.bind]

theorem land_none_of_main {st : FState} {c : ChangeId} {o : CObj} (hx : st.changes[c]? = some o)
    (hm : st.mainSet.contains c = true) : st.land c = none := by
  unfold FState.land; simp only [hx, hm, bind, Option.bind, ↓reduceIte]

theorem land_none_of_deps {st : FState} {c : ChangeId} {o : CObj} (hx : st.changes[c]? = some o)
    (ha : o.deps.all st.mainSet.contains = false) : st.land c = none := by
  unfold FState.land
  simp only [hx, ha, bind, Option.bind, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
  split
  · rfl
  · rfl

theorem land_ok {st : FState} {c : ChangeId} {o : CObj} (hx : st.changes[c]? = some o)
    (hm : st.mainSet.contains c = false) (ha : o.deps.all st.mainSet.contains = true) :
    st.land c = some (landState st c o.deps) := by
  unfold FState.land landState
  simp only [hx, hm, ha, bind, Option.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem submit_none_of {st : FState} {o : CObj} (hc : st.changes.contains o.id = true) :
    st.submit o = none := by
  unfold FState.submit; simp only [hc, ↓reduceIte]

theorem submit_some_of {st : FState} {o : CObj} (hc : st.changes.contains o.id = false) :
    ∃ s, st.submit o = some s := by
  unfold FState.submit
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The `headIs` component of `FState.landHead` is `headIsOf`. -/
theorem landHead_snd (st : FState) (i : ChangeId) (deps : List ChangeId) (m : PMapF) :
    (st.landHead i deps m).2 = headIsOf st.main st.headIs deps i := by
  unfold FState.landHead headIsOf
  split <;> simp_all <;> split <;> rfl

theorem all_congr {f g : ChangeId → Bool} (h : ∀ i : ChangeId, f i = g i) :
    ∀ l : List ChangeId, l.all f = l.all g
  | [] => rfl
  | a :: l => by simp only [List.all_cons, h a, all_congr h l]

/-! ### One record -/

/-- **One record: the scan checks what `replay` checks, and keeps `Sim`.** -/
theorem sstep_sim {os : FObjs} {S : Small} {st : FState} (ho : st.objs = os)
    (h : Sim S st) (r : Record Cli.Hash) : SimE (sstep os S r) (FState.replay st r) := by
  cases r with
  | submit hh =>
    simp only [sstep, FState.replay, ← ho, getObjB_eq]
    cases hg : FObjs.getObj cobjC st.objs hh with
    | none => simp only [hg]; exact rfl
    | some o =>
      have hds : S.deps.contains o.id = st.changes.contains o.id := sim_deps_contains h o.id
      simp only [hg]
      cases hc : st.changes.contains o.id with
      | true =>
        rw [submit_none_of hc]
        simp only [hds, hc, ↓reduceIte]
        exact rfl
      | false =>
        obtain ⟨s, hs⟩ := submit_some_of hc
        have F := submit_facts hs
        rw [hs]
        simp only [hds, hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact h.main.trans F.main.symm
        · exact (congrArg (·.push o.id) h.storeOrder).trans F.storeOrder.symm
        · rw [h.nextId, F.nextId]
        · rw [h.nextChange, F.nextChange]
        · exact h.headIs.trans F.headIs.symm
        · rw [List.reverse_cons, h.log]
        · intro i
          rw [F.changes, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
          by_cases hi : o.id = i
          · subst hi; simp
          · have h1 : (o.id == i) = false := beq_eq_false_iff_ne.2 hi
            simp only [h1, Bool.false_eq_true, ↓reduceIte]
            exact h.deps i
        · intro i; rw [F.mainSet]; exact h.mainSet i
  | land c =>
    simp only [sstep, FState.replay]
    cases hx : st.changes[c]? with
    | none =>
      have hd : S.deps[c]? = none := by rw [h.deps c, hx]; rfl
      rw [land_none_of_changes hx, hd]
      exact rfl
    | some o =>
      have hd : S.deps[c]? = some o.deps := by rw [h.deps c, hx]; rfl
      rw [hd]
      cases hm : st.mainSet.contains c with
      | true =>
        rw [land_none_of_main hx hm]
        simp only [h.mainSet c, hm, ↓reduceIte]
        exact rfl
      | false =>
        cases ha : o.deps.all st.mainSet.contains with
        | false =>
          rw [land_none_of_deps hx ha]
          simp only [h.mainSet c, hm, Bool.false_eq_true, ↓reduceIte,
            all_congr h.mainSet o.deps, ha, Bool.not_false]
          exact rfl
        | true =>
          rw [land_ok hx hm ha]
          simp only [landState, h.mainSet c, hm, Bool.false_eq_true, ↓reduceIte,
            all_congr h.mainSet o.deps, ha, Bool.not_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact congrArg (·.push c) h.main
          · exact h.storeOrder
          · exact h.nextId
          · exact h.nextChange
          · show headIsAfter S o.deps c = (st.landHead c o.deps (st.landMap c o.deps)).2
            rw [landHead_snd, headIsAfter, h.main, h.headIs]
          · rw [List.reverse_cons, h.log]
          · exact h.deps
          · intro i
            rw [Std.HashSet.contains_insert, Std.HashSet.contains_insert, h.mainSet i]


/-! ### The whole log -/

theorem replay_objs' {st s : FState} {r : Record Cli.Hash} (h : FState.replay st r = .ok s) :
    s.objs = st.objs := (replay_withObjs h (fun _ _ x => x)).2

/-- **The whole log: the scan keeps `Sim` and fails exactly where `replay` fails.** -/
theorem sfold_sim {os : FObjs} : ∀ (rs : List (Record Cli.Hash)) {S : Small} {st : FState},
    st.objs = os → Sim S st → SimE (rs.foldlM (sstep os) S) (rs.foldlM FState.replay st)
  | [], _, _, _, h => h
  | r :: rs, S, st, ho, h => by
    simp only [List.foldlM_cons, bind, Except.bind]
    have hstep := sstep_sim ho h r
    cases hs : sstep os S r with
    | error e =>
      cases hr : FState.replay st r with
      | error e' => rw [hs, hr] at hstep; exact hstep
      | ok st' => rw [hs, hr] at hstep; exact hstep.elim
    | ok S' =>
      cases hr : FState.replay st r with
      | error e' => rw [hs, hr] at hstep; exact hstep.elim
      | ok st' =>
        rw [hs, hr] at hstep
        exact sfold_sim rs ((replay_objs' hr).trans ho) hstep

theorem sim_empty (os : FObjs) : Sim {} { (default : FState) with objs := os } where
  main := rfl
  storeOrder := rfl
  nextId := rfl
  nextChange := rfl
  headIs := rfl
  log := rfl
  deps i := by
    have he : (default : FState).changes = (∅ : Std.HashMap ChangeId CObj) := rfl
    rw [he]; simp
  mainSet i := by
    have he : (default : FState).mainSet = (∅ : Std.HashSet ChangeId) := rfl
    rw [he]

/-- **The scan is the load**: the same stores are refused, with the same
message, and on a store that loads the scan's small state is the loaded
state's. -/
theorem bootScan_sim (ob lb : ByteArray) : SimE (bootScan ob lb) (FState.loadB ob lb) := by
  unfold bootScan FState.loadB
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  cases hr : readFramesB ob 0 with
  | mk objs oend =>
  dsimp only
  cases ht : (oend == ob.size) with
  | false => simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact rfl
  | true =>
    simp only [ht, ↓reduceIte]
    cases hp : objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) ({} : FObjs) with
    | none => simp only [hp]; exact rfl
    | some os =>
      simp only [hp]
      cases hl : readRecords Codec.bytes lb.toList with
      | mk rs ok =>
      dsimp only
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact rfl
      | true =>
        simp only [↓reduceIte]
        cases rs with
        | none => dsimp only; exact rfl
        | some rs0 => exact sfold_sim (os := os) rs0 rfl (sim_empty os)

/-! ## The reads at boot -/

/-- **`BootSound`** (`Iface`): for any store bytes, `bootRd` gives the reads of
what loading gives, and refuses what loading refuses with the same message. -/
theorem boot_sound (D : ByteArray → ByteArray → Rds)
    (hD : ∀ ob lb st, FState.loadB ob lb = .ok st → (D ob lb).Agrees st) :
    BootSound (fun ob lb => bootRd (D ob lb) ob lb) := by
  intro ob lb
  show ReadsFor (bootRd (D ob lb) ob lb) (FState.loadB ob lb)
  have h := bootScan_sim ob lb
  unfold ReadsFor bootRd
  simp only [Except.map]
  cases hs : bootScan ob lb with
  | error e =>
    cases hl : FState.loadB ob lb with
    | error e2 => rw [hs, hl] at h; exact h
    | ok st => rw [hs, hl] at h; exact h.elim
  | ok S =>
    cases hl : FState.loadB ob lb with
    | error e' => rw [hs, hl] at h; exact h.elim
    | ok st =>
      rw [hs, hl] at h
      have hd := hD ob lb st hl
      exact { main := h.main, storeOrder := h.storeOrder, nextId := h.nextId,
              nextChange := h.nextChange, headIs := h.headIs, log := h.log,
              obj := hd.obj, hasObj := hd.hasObj, writers := hd.writers, head := hd.head,
              snap := hd.snap, op := hd.op, anc := hd.anc, text := hd.text }

/-! ### The board's two corollaries, for any sound boot -/

/-- The board's `bootRd_agrees`: reads at boot stand for a store that loads. -/
theorem agrees_of_bootSound {boot : ByteArray → ByteArray → Except String Rd}
    (hb : BootSound boot) {ob lb : ByteArray} {R : Rd} (h : boot ob lb = .ok R) :
    ∃ st, FState.loadB ob lb = .ok st ∧ R.Agrees st := by
  have hr := hb ob lb
  unfold ReadsFor at hr
  rw [h] at hr
  cases hl : FState.loadB ob lb with
  | error e => rw [hl] at hr; exact hr.elim
  | ok st => rw [hl] at hr; exact ⟨st, rfl, hr⟩

/-- The board's `bootRd_ok`: a store that loads boots. -/
theorem ok_of_bootSound {boot : ByteArray → ByteArray → Except String Rd}
    (hb : BootSound boot) {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) :
    ∃ R, boot ob lb = .ok R ∧ R.Agrees st := by
  have hr := hb ob lb
  unfold ReadsFor at hr
  rw [h] at hr
  cases hc : boot ob lb with
  | error e => rw [hc] at hr; exact hr.elim
  | ok R => rw [hc] at hr; exact ⟨R, rfl, hr⟩


/-! ### A closed instance: the reads of a loaded state

`BootSound` is inhabited today, before P1's mapped reads land: answer the
function fields from the state the bytes load to (`Rds.ofState`, the `Rds` half
of `Iface`'s `Rd.ofState`). This is what the check runs against; P1's `rdDisk`
replaces `rdsOfBytes` and keeps the theorem. -/

/-- `Rd.ofState`'s function fields. -/
def Rds.ofState (st : FState) : Rds where
  obj i := st.changes[i]?
  hasObj h := (st.objs.objs.lookup h).isSome
  writers p := (writersIx st).getD p []
  head p := st.head.get p
  snap i p := st.snapAt i p
  op x := st.env.ops[x]?
  anc x := st.env.anc[x]?
  text x := st.texts[x]?

theorem Rds.ofState_agrees (st : FState) : (Rds.ofState st).Agrees st where
  obj _ := rfl
  hasObj _ := rfl
  writers _ := rfl
  head _ := rfl
  snap _ _ _ := rfl
  op _ := rfl
  anc _ := rfl
  text _ := rfl

/-- The reads of what the bytes load to, when they load. -/
def rdsOfBytes (ob lb : ByteArray) : Rds :=
  match FState.loadB ob lb with
  | .ok st => Rds.ofState st
  | .error _ => default

/-- **`BootSound` is inhabited**: `bootRd` over the loaded state's reads. -/
theorem boot_sound_ofState : BootSound (fun ob lb => bootRd (rdsOfBytes ob lb) ob lb) :=
  boot_sound rdsOfBytes fun ob lb st hl => by
    unfold rdsOfBytes
    rw [hl]
    exact Rds.ofState_agrees st


/-! ## The reads after a batch (C27-S4-P8, second half)

A landing appends objects and records to the two files, and the mapped tables
are rewritten only afterwards, so between the two the daemon's reads are the
old reads plus what the batch adds: `Rd.after`.

### What a batch needs that `Rd` does not have

`FState.extend` reads two things `Rd` cannot answer.

* **An object by hash.** It puts the batch's objects into `st.objs`, which
  fails when a hash is stored with *different* bytes, and `FState.replay`
  decodes the object at a hash that may be in the store rather than in the
  batch -- the store holds objects the log never submitted exactly when a
  crash fell between the two appends (`mochi recover`). `Rd.hasObj` gives
  only `isSome`, and `FState.Inv` says nothing about `st.objs`, so the result
  is not a function of `Rd` and `st.Inv` (see `BOARD-PENDING.md`, decision 2).
  `RdX.objAt` is the mapped objects file's bytes by hash, which is what P1's
  `Disk/ObjB` reads.
* **What `submit` derived for a change**: its expanded tree ops, its line op
  ids per key, the keys it writes, and whether it is on main. On a store with
  `FState.Inv` these follow from `Rd.obj` (`Rd2.ofRd`), but a batch is any
  batch, and the state after one of its records need not satisfy `Inv`; so
  they travel with the reads through the batch (`Rd2`).

Nothing here changes `Rd`, `Rd.Agrees` or `AfterSound`. -/

/-- The read `Rd` lacks: an object's bytes by hash (the mapped objects file). -/
structure RdX where
  objAt : Cli.Hash → Option ByteArray

/-- `RdX` answers the store's objects. -/
structure RdX.Agrees (X : RdX) (st : FState) : Prop where
  objAt : ∀ h, X.objAt h = st.objs.get h

/-- `Rd` with what `submit` derives for a change: the four reads a landing
needs of the change it lands. -/
structure Rd2 extends Rd where
  /-- a change's expanded tree ops (`FState.treeOps`) -/
  tops : ChangeId → Array Tree.Op
  /-- a change's tree op ids (`FState.treeIds`) -/
  tids : ChangeId → List Nat
  /-- a change's line op ids at a key (`FState.lineIds`) -/
  lids : ChangeId → Path → List Nat
  /-- the keys a change writes (`FState.writesOf`), as a list of them -/
  wrt : ChangeId → List Path
  /-- whether a change is on main (`FState.mainSet`) -/
  inMain : ChangeId → Bool

/-- `Rd.Agrees`, and the four for every stored change. -/
structure Rd2.Agrees (R : Rd2) (st : FState) : Prop extends Rd.Agrees R.toRd st where
  tops : ∀ i, st.changes.contains i = true → R.tops i = st.treeOps.getD i #[]
  tids : ∀ i, R.tids i = st.treeIds.getD i []
  lids : ∀ i (k : String) (ks : List String), st.changes.contains i = true →
    R.lids i (k :: ks) = st.lineIds i (k :: ks)
  wrt : ∀ i p, st.changes.contains i = true → ((p ∈ R.wrt i) ↔ (p ∈ st.writesOf i))
  inMain : ∀ i, R.inMain i = st.mainSet.contains i

/-- `ReadsFor` on `Rd2`. -/
def ReadsFor2 : Except String Rd2 → Except String FState → Prop
  | .ok R, .ok st => R.Agrees st
  | .error e, .error e' => e = e'
  | _, _ => False

/-- **`AfterSound` with the one read `Rd` lacks** (`Iface`'s `AfterSound`, with
`RdX` and `Rd2` added and nothing taken away): for reads of a loaded state with
the store invariant, the reads after a batch stand for the state after it, and
fail exactly when extending fails, with the same message. -/
def AfterSoundX (after : RdX → Rd2 → List Bytes → List Bytes → Except String Rd2) : Prop :=
  ∀ (X : RdX) (R : Rd2) (st : FState) (ob lb : ByteArray) (xs ys : List Bytes),
    FState.loadB ob lb = .ok st → st.Inv → R.Agrees st → X.Agrees st →
      ReadsFor2 (after X R xs ys) (st.extend xs ys)

/-! ### A submit on the reads

`FState.submit` derives the change's tree ops over its *ancestors'* tree op
ids, so the reads need a change's tree op ids at every id, not only at the
changes the store holds -- which is sound because a loaded state has tree op
ids only where it has a change (`TidsDom`, `load_tidsDom`), and a batch keeps
that (`submit_tidsDom`). -/

/-- Tree op ids only where there is a change. -/
def TidsDom (st : FState) : Prop :=
  ∀ i, st.treeIds.contains i = true → st.changes.contains i = true

theorem submit_tidsDom {st st' : FState} {o : CObj} (h : TidsDom st) (hs : st.submit o = some st') :
    TidsDom st' := by
  have F := submit_facts hs
  intro i hi
  rw [F.treeIds, Std.HashMap.contains_insert, Bool.or_eq_true] at hi
  rw [F.changes, Std.HashMap.contains_insert, Bool.or_eq_true]
  exact hi.imp id (h i)

theorem land_tidsDom {st st' : FState} {c : ChangeId} (h : TidsDom st) (hs : st.land c = some st') :
    TidsDom st' := by
  obtain ⟨o, -, -, -, rfl⟩ := FState.land_facts hs
  exact h

theorem replay_tidsDom {st st' : FState} {r : Record Cli.Hash} (h : TidsDom st)
    (hr : FState.replay st r = .ok st') : TidsDom st' := by
  cases r with
  | submit hh =>
    simp only [FState.replay] at hr
    cases hg : FObjs.getObj cobjC st.objs hh with
    | none => simp [hg] at hr
    | some o =>
      simp only [hg] at hr
      cases hs : FState.submit o st with
      | none => simp [hs] at hr
      | some s1 =>
        simp only [hs] at hr
        cases hr
        have hd := submit_tidsDom h hs
        intro i hi
        exact hd i hi
  | land c =>
    simp only [FState.replay] at hr
    cases hl : FState.land c st with
    | none => simp [hl] at hr
    | some s1 =>
      simp only [hl] at hr
      cases hr
      have hd := land_tidsDom h hl
      intro i hi
      exact hd i hi

theorem replays_tidsDom : ∀ (rs : List (Record Cli.Hash)) {st st' : FState}, TidsDom st →
    rs.foldlM FState.replay st = .ok st' → TidsDom st'
  | [], _, _, h, hr => by cases hr; exact h
  | r :: rs, st, st', h, hr => by
    simp only [List.foldlM_cons] at hr
    cases h1 : FState.replay st r with
    | error e => rw [h1] at hr; cases hr
    | ok s => rw [h1] at hr; exact replays_tidsDom rs (replay_tidsDom h h1) hr

/-- **A loaded state has tree op ids only where it has a change.** -/
theorem load_tidsDom {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) : TidsDom st := by
  obtain ⟨os, rs, -, -, -, hf⟩ := load_ok h
  refine replays_tidsDom rs ?_ hf
  intro i hi
  have e : ((default : FState).treeIds).contains i = false := by
    have : (default : FState).treeIds = (∅ : Std.HashMap ChangeId (List Nat)) := rfl
    rw [this]; simp
  simp only at hi
  rw [e] at hi; cases hi

/-! ### The four extra reads from `Rd`, on a store with `FState.Inv` -/

/-- A change's tree op ids. -/
def tidsOf (R : Rd) (i : ChangeId) : List Nat :=
  match R.obj i with
  | some o => (atKey o.edits []).map (·.id)
  | none => []

/-- `FState.base i []`: the tree op ids of `i`'s ancestors, sorted. -/
def baseNilOf (R : Rd) (i : ChangeId) : List Nat :=
  sortIds (((R.anc i).getD {}).toList.flatMap (tidsOf R))

/-- `FState.treeOps`: a change's tree ops, expanded over its ancestors'. -/
def topsOf (R : Rd) (i : ChangeId) : Array Tree.Op :=
  match R.obj i with
  | some o =>
    if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
      (treeExp (baseNilOf R i) (atKey o.edits [])).toArray
    else #[]
  | none => #[]

/-- `FState.lineIds`: a change's line op ids at a key. -/
def lidsOf (R : Rd) (i : ChangeId) : Path → List Nat
  | [] => []
  | k :: ks =>
    match R.obj i with
    | some o => (atKey o.edits (k :: ks)).map (·.id)
    | none => []

/-- The keys a change writes, up to membership (`FState.writesOf`). -/
def wrtOf (R : Rd) (i : ChangeId) : List Path :=
  match R.obj i with
  | some o => o.edits.map (·.key)
  | none => []

theorem fold_insert_contains (i : ChangeId) : ∀ (l : List ChangeId) (s : Std.HashSet ChangeId),
    (l.foldl (fun s x => s.insert x) s).contains i = (l.contains i || s.contains i)
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldl_cons, fold_insert_contains i l, Std.HashSet.contains_insert,
      List.contains_cons, show (a == i) = (i == a) from by
        cases hx : (a == i) with
        | true => rw [(beq_iff_eq).1 hx]; simp
        | false => exact (beq_eq_false_iff_ne.2 (fun he => (beq_eq_false_iff_ne.1 hx) he.symm)).symm]
    cases hb : (i == a) <;> cases h1 : (l.contains i) <;> cases h2 : (s.contains i) <;> rfl

/-- **`Rd2` from `Rd`** on a store with the invariant (`ofRd_agrees`): what
`submit` derived for a change follows from the change. The main set is built
once, so `inMain` is a lookup rather than a scan of the main list. -/
def Rd2.ofRd (R : Rd) : Rd2 :=
  let ms := R.main.foldl (fun s i => s.insert i) (∅ : Std.HashSet ChangeId)
  { R with
    tops := topsOf R
    tids := tidsOf R
    lids := lidsOf R
    wrt := wrtOf R
    inMain := fun i => ms.contains i }

theorem obj_of_contains {st : FState} {i : ChangeId} (hi : st.changes.contains i = true) :
    ∃ o, st.changes[i]? = some o := by
  rw [Std.HashMap.contains_eq_isSome_getElem?] at hi
  exact Option.isSome_iff_exists.1 hi

theorem getD_anc {R : Rd} {st : FState} (h : R.Agrees st) (i : ChangeId) :
    ((R.anc i).getD {}) = st.env.anc.getD i {} := by
  rw [h.anc i, Std.HashMap.getD_eq_getD_getElem?]

theorem tidsOf_eq {R : Rd} {st : FState} (I : st.Inv) (h : R.Agrees st) {a : ChangeId}
    (ha : st.changes.contains a = true) : tidsOf R a = st.treeIds.getD a [] := by
  obtain ⟨o, ho⟩ := obj_of_contains ha
  unfold tidsOf
  rw [h.obj a, ho, I.treeIds a o ho]

theorem baseNilOf_eq {R : Rd} {st : FState} (I : st.Inv) (h : R.Agrees st) (i : ChangeId) :
    baseNilOf R i = st.base i [] := by
  unfold baseNilOf FState.base
  rw [getD_anc h i]
  congr 1
  exact Fast.flatMap_congr' fun a ha => tidsOf_eq I h (I.ancReg i a (Std.TreeSet.mem_toList.1 ha))

theorem topsOf_eq {R : Rd} {st : FState} (I : st.Inv) (h : R.Agrees st) {i : ChangeId}
    (hi : st.changes.contains i = true) : topsOf R i = st.treeOps.getD i #[] := by
  obtain ⟨o, ho⟩ := obj_of_contains hi
  have e : (st.treeOps.getD i #[]).toList = treeExp (baseNilOf R i) (atKey o.edits []) := by
    rw [I.treeOps i o ho, baseNilOf_eq I h i]
  unfold topsOf
  rw [h.obj i, ho]
  simp only
  by_cases hany : (o.edits.any fun e => match e with | .tree .. => true | .line .. => false) = true
  · rw [if_pos hany]
    apply Array.toList_inj.1
    rw [e]
  · rw [if_neg hany]
    apply Array.toList_inj.1
    rw [e, atKey_nil_of_noTree (Bool.eq_false_iff.2 hany)]
    rfl

theorem lidsOf_eq {R : Rd} {st : FState} (I : st.Inv) (h : R.Agrees st) {i : ChangeId}
    (hi : st.changes.contains i = true) (k : String) (ks : List String) :
    lidsOf R i (k :: ks) = st.lineIds i (k :: ks) := by
  obtain ⟨o, ho⟩ := obj_of_contains hi
  unfold lidsOf
  rw [h.obj i, ho, I.lineIds i o ho k ks]

theorem wrtOf_eq {R : Rd} {st : FState} (I : st.Inv) (h : R.Agrees st) {i : ChangeId}
    (hi : st.changes.contains i = true) (p : Path) : (p ∈ wrtOf R i) ↔ (p ∈ st.writesOf i) := by
  obtain ⟨o, ho⟩ := obj_of_contains hi
  have hw : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  unfold wrtOf
  rw [h.obj i, ho]
  simp only
  rw [I.mem_writesOf ho p, hw]

/-- **The four extra reads are the state's**, on a store with the invariant. -/
theorem ofRd_agrees {R : Rd} {st : FState} (I : st.Inv) (hT : TidsDom st) (h : R.Agrees st) :
    (Rd2.ofRd R).Agrees st where
  toAgrees := h
  tops i hi := topsOf_eq I h hi
  tids i := by
    by_cases hc : st.changes.contains i = true
    · exact tidsOf_eq I h hc
    · have hd : st.treeIds.contains i = false := by
        cases hx : st.treeIds.contains i with
        | false => rfl
        | true => exact absurd (hT i hx) hc
      have ho : R.obj i = none := by
        rw [h.obj i]
        cases hx : st.changes[i]? with
        | none => rfl
        | some o => exact absurd (by rw [Std.HashMap.contains_eq_isSome_getElem?, hx]; rfl) hc
      show tidsOf R i = st.treeIds.getD i []
      unfold tidsOf
      rw [ho]
      refine (Std.HashMap.getD_eq_fallback ?_).symm
      simp [Std.HashMap.mem_iff_contains, hd]
  lids i k ks hi := lidsOf_eq I h hi k ks
  wrt i p hi := wrtOf_eq I h hi p
  inMain i := by
    show (R.main.foldl (fun s i => s.insert i) (∅ : Std.HashSet ChangeId)).contains i =
      st.mainSet.contains i
    rw [← Array.foldl_toList, fold_insert_contains, h.main, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    rw [show ((∅ : Std.HashSet ChangeId).contains i = true) = False from by simp]
    simp only [or_false]
    exact (I.mainSet i).symm

/-! ### A key's graph from the reads

A line graph asks its environment for the op at an id and for the order
between two ops (`Env.hb`, through a change's ancestors): `Rd.op` and `Rd.anc`
answer both, at every id and every change. So the environment of the ids a
graph and a list of ops mention -- `Env.restrict`, whose two maps are built
from exactly those two lookups (`Rd.envOf`, `envOf_eq`) -- builds the same
graph as the store's environment (`KeyEnv.apply_agree`, `applyR_eq`). Nothing
here needs `FState.Inv`: the ids a graph refers to are read off the graph
(`flIds`), and that every op is filed under its own id travels with the batch
(`KeyEnv.EnvIds`, `KeyEnv.replays_ids`). -/

/-- `Env.restrict` on the reads. -/
def Rd.envOf (R : Rd) (ids : List Nat) : Env :=
  let cs := KeyEnv.dedupN ((ids.filterMap R.op).map (·.chg)) {}
  ⟨KeyEnv.buildMap R.op ids,
    KeyEnv.buildMap (fun c => some (KeyEnv.keepSet cs ((R.anc c).getD {}))) cs⟩

theorem envOf_eq {R : Rd} {st : FState} (h : R.Agrees st) (ids : List Nat) :
    R.envOf ids = st.env.restrict ids := by
  have ho : R.op = fun i => st.env.ops[i]? := funext h.op
  have ha : (fun c => some (KeyEnv.keepSet (KeyEnv.chgsOf st.env ids) ((R.anc c).getD {}))) =
      (fun c => some (KeyEnv.keepSet (KeyEnv.chgsOf st.env ids) (st.env.anc.getD c {}))) := by
    funext c; rw [getD_anc h c]
  unfold Rd.envOf Env.restrict KeyEnv.chgsOf
  rw [ho]
  simp only
  rw [show (KeyEnv.dedupN (((ids.filterMap fun i => st.env.ops[i]?)).map (·.chg)) {}) =
      KeyEnv.chgsOf st.env ids from rfl, ha]

/-- The ids a graph refers to: its ops, its deletes, and the creators of its
incoming edges -- exactly what `KeyEnv.Inv` asks about (`flIds_inv`). -/
def flIds (s : FL) : List Nat :=
  s.opsRev ++ (s.dels.toList.flatMap (·.2)) ++ (s.inc.toList.flatMap fun e => e.2.map FEdge.creator)

theorem flIds_inv (s : FL) (l : List Nat) : KeyEnv.Inv (fun x => x ∈ flIds s ++ l) s where
  ops i hi := by
    refine List.mem_append.2 (.inl ?_)
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl hi)))
  dels y q hq := by
    rcases hy : s.dels[y]? with _ | v
    · rw [Std.TreeMap.getD_eq_getD_getElem?, hy] at hq; simp at hq
    · rw [Std.TreeMap.getD_eq_getD_getElem?, hy] at hq
      simp only [Option.getD_some] at hq
      refine List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr ?_)))))
      exact List.mem_flatMap.2 ⟨(y, v), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hy, hq⟩
  inc x e he := by
    rcases hy : s.inc[x]? with _ | v
    · rw [Std.TreeMap.getD_eq_getD_getElem?, hy] at he; simp at he
    · rw [Std.TreeMap.getD_eq_getD_getElem?, hy] at he
      simp only [Option.getD_some] at he
      refine List.mem_append.2 (.inl (List.mem_append.2 (.inr ?_)))
      exact List.mem_flatMap.2 ⟨(x, v),
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hy, List.mem_map.2 ⟨e, he, rfl⟩⟩

/-- **A graph built with the reads' environment of the ids it can mention.** -/
def applyR (R : Rd) (ids : List Nat) (s : FL) : FL :=
  FL.apply (R.envOf (flIds s ++ ids)) ids s

theorem applyR_eq {R : Rd} {st : FState} (h : R.Agrees st) (hE : KeyEnv.EnvIds st.env)
    (ids : List Nat) (s : FL) : applyR R ids s = FL.apply st.env ids s := by
  have A := KeyEnv.restrict_agree hE (flIds s ++ ids)
  obtain ⟨e, -⟩ := KeyEnv.apply_agree A ids
    (fun i hi => List.mem_append.2 (.inr hi)) (flIds_inv s ids)
  unfold applyR
  rw [envOf_eq h, ← e]

/-! ### A change's own ops, and a merge of snapshots, from the reads -/

/-- `FState.applyOwn` from the reads. -/
def applyOwnR (R : Rd2) (c : ChangeId) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (R.tops c) X
  | k :: ks => .lines (applyR R.toRd (R.lids c (k :: ks)) X.asLines)

theorem applyOwnR_eq {R : Rd2} {st : FState} (h : R.Agrees st) (hE : KeyEnv.EnvIds st.env)
    {c : ChangeId} (hc : st.changes.contains c = true) (p : Path) (X : FRC) :
    applyOwnR R c p X = st.applyOwn c p X := by
  cases p with
  | nil => unfold applyOwnR FState.applyOwn; rw [h.tops c hc]
  | cons k ks =>
    unfold applyOwnR FState.applyOwn
    dsimp only
    rw [h.lids c k ks hc, applyR_eq h.toAgrees hE]
    rfl

/-- `FRC.join` from the reads. -/
def joinR (R : Rd) (p : Path) (a b : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree b.treeOps a
  | _ :: _ => .lines (if b.asLines.opsRev.isEmpty then a.asLines else applyR R b.asLines.ops a.asLines)

theorem joinR_eq {R : Rd} {st : FState} (h : R.Agrees st) (hE : KeyEnv.EnvIds st.env)
    (p : Path) (a b : FRC) : joinR R p a b = FRC.join st.env p a b := by
  cases p with
  | nil => rfl
  | cons k ks =>
    unfold joinR FRC.join FL.join
    dsimp only
    split
    · rfl
    · rw [applyR_eq h hE]

/-- `FState.mergeSnaps` from the reads. -/
def mergeSnapsR (R : Rd2) (p : Path) : List ChangeId → FRC
  | [] => FRC.empty p
  | [d] => R.snap d p
  | d :: ds => joinR R.toRd p (R.snap d p) (mergeSnapsR R p ds)

theorem mergeSnapsR_eq {R : Rd2} {st : FState} (h : R.Agrees st) (hE : KeyEnv.EnvIds st.env)
    (p : Path) : ∀ (ds : List ChangeId), (∀ d ∈ ds, d ∈ st.main.toList) →
      mergeSnapsR R p ds = st.mergeSnaps p ds
  | [], _ => rfl
  | [d], hds => h.toAgrees.snap d (hds d List.mem_cons_self) p
  | d :: d' :: ds, hds => by
    show joinR R.toRd p (R.snap d p) (mergeSnapsR R p (d' :: ds)) =
      FRC.join st.env p (st.snapAt d p) (st.mergeSnaps p (d' :: ds))
    rw [h.toAgrees.snap d (hds d List.mem_cons_self) p,
      mergeSnapsR_eq h hE p (d' :: ds) (fun x hx => hds x (List.mem_cons_of_mem d hx)),
      joinR_eq h.toAgrees hE]

/-! ### At a key no dependency and the change itself leave anything -/

theorem mergeSnaps_empty (st : FState) (p : Path) : ∀ (ds : List ChangeId),
    (∀ d ∈ ds, st.snapAt d p = FRC.empty p) → st.mergeSnaps p ds = FRC.empty p
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: d' :: ds, h => by
    show FRC.join st.env p (st.snapAt d p) (st.mergeSnaps p (d' :: ds)) = FRC.empty p
    rw [h d List.mem_cons_self,
      mergeSnaps_empty st p (d' :: ds) (fun x hx => h x (List.mem_cons_of_mem d hx))]
    cases p <;> rfl

theorem tops_empty_of {st : FState} {c : ChangeId} (hp : ([] : Path) ∉ st.writesOf c) :
    st.treeOps.getD c #[] = #[] := by
  unfold FState.writesOf at hp
  by_cases he : (st.treeOps.getD c #[]).isEmpty
  · exact Array.isEmpty_iff.1 he
  · exact absurd (List.mem_append.2 (.inl (by simp [he]))) hp

theorem lookup_key_mem : ∀ (l : List (Path × List Nat)) (a : Path) (v : List Nat),
    l.lookup a = some v → a ∈ l.map (·.1)
  | [], a, v, h => by simp [List.lookup] at h
  | (q, w) :: l, a, v, h => by
    rw [List.lookup_cons] at h
    by_cases hq : a = q
    · subst hq; simp
    · have hb : (a == q) = false := by simp [hq]
      rw [hb] at h
      simp only [List.map_cons, List.mem_cons]
      exact .inr (lookup_key_mem l a v h)

theorem lineIds_empty_of {st : FState} {c : ChangeId} {k : String} {ks : List String}
    (hp : (k :: ks) ∉ st.writesOf c) : st.lineIds c (k :: ks) = [] := by
  unfold FState.writesOf at hp
  have hn : (k :: ks) ∉ (st.lineOps.getD c []).map (·.1) := fun hm =>
    hp (List.mem_append.2 (.inr hm))
  unfold FState.lineIds
  rcases hx : (st.lineOps.getD c []).lookup (k :: ks) with _ | v
  · rfl
  · exact absurd (lookup_key_mem _ _ _ hx) hn

theorem applyOwn_empty (st : FState) (c : ChangeId) (p : Path) (hp : p ∉ st.writesOf c) :
    st.applyOwn c p (FRC.empty p) = FRC.empty p := by
  cases p with
  | nil => unfold FState.applyOwn; rw [tops_empty_of hp]; rfl
  | cons k ks =>
    unfold FState.applyOwn
    rw [show ((st.lineOps.getD c []).lookup (k :: ks)).getD [] = [] from lineIds_empty_of hp]
    rfl


/-! ### A landing on the reads

`FState.land` changes four things: the main list, the landed change's snapshot
(`landMap`), the head (`landHead`), and `headIs`. Each is read off the
reads at the key asked for; everything else the state holds is untouched, so
the other reads are the old ones. -/

/-- `FState.landMap`, at a key, from the reads. -/
def landMapR (R : Rd2) (c : ChangeId) (deps : List ChangeId) (p : Path) : FRC :=
  match deps with
  | [d] => if p ∈ R.wrt c then applyOwnR R c p (R.snap d p) else R.snap d p
  | ds => applyOwnR R c p (mergeSnapsR R p ds)

/-- `FState.landHead`'s head, as `headIsOf` says which of the two it is. -/
theorem landHead_fst (st : FState) (i : ChangeId) (deps : List ChangeId) (m : PMapF) :
    (st.landHead i deps m).1 =
      if (headIsOf st.main st.headIs deps i).isSome then m else st.headApply i := by
  unfold FState.landHead headIsOf
  split <;> simp_all <;> split <;> rfl

/-- `FState.landHead`'s head, at a key, from the reads. -/
def landHeadR (R : Rd2) (c : ChangeId) (deps : List ChangeId) (p : Path) : FRC :=
  if (headIsOf R.main R.headIs deps c).isSome then landMapR R c deps p
  else if p ∈ R.wrt c then applyOwnR R c p (R.head p) else R.head p

/-- The reads after landing change `c` on `deps`. -/
def Rd2.landedOn (R : Rd2) (c : ChangeId) (deps : List ChangeId) : Rd2 :=
  { R with
    main := R.main.push c
    headIs := headIsOf R.main R.headIs deps c
    log := R.log ++ [.land c]
    snap := fun i p => if i = c then landMapR R c deps p else R.snap i p
    head := landHeadR R c deps
    inMain := fun i => c == i || R.inMain i }

/-- What the reads carry through a batch: they are the state's, the main list
and `mainSet` say the same thing, and every op is filed under its own id.
The last two are not `FState.Inv`: they survive any batch (`land` pushes the
same change onto both; `KeyEnv.replays_ids`), which `Inv` need not. -/
structure AfterInv (R : Rd2) (st : FState) : Prop where
  agrees : R.Agrees st
  tidsDom : TidsDom st
  ordMem : ∀ i, i ∈ st.storeOrder.toList → st.changes.contains i = true
  mainSet : ∀ i, st.mainSet.contains i = true ↔ i ∈ st.main.toList
  envIds : KeyEnv.EnvIds st.env

/-- **A landing on the reads**: `FState.replay`'s `.land` on `Rd2`. -/
def rland (R : Rd2) (c : ChangeId) : Except String Rd2 := do
  let some o := R.obj c | throw s!"cannot land change {c}"
  if R.inMain c then throw s!"cannot land change {c}"
  if !(o.deps.all R.inMain) then throw s!"cannot land change {c}"
  pure (R.landedOn c o.deps)

theorem landMap_get_multi {R : Rd2} {st : FState} (h : AfterInv R st) {c : ChangeId}
    (hc : st.changes.contains c = true) (ds : List ChangeId)
    (hds : ∀ d ∈ ds, d ∈ st.main.toList) (p : Path) :
    applyOwnR R c p (mergeSnapsR R p ds) =
      ((((ds.flatMap fun d => (st.snaps.getD d {}).toList.map (·.1)) ++ st.writesOf c).eraseDups).foldl
        (fun m q => m.insert q (st.applyOwn c q (st.mergeSnaps q ds))) ({} : PMapF)).get p := by
  rw [FState.getD_foldl_insert (fun q => st.applyOwn c q (st.mergeSnaps q ds)) p,
    applyOwnR_eq h.agrees h.envIds hc, mergeSnapsR_eq h.agrees h.envIds p ds hds]
  by_cases hk : p ∈ (((ds.flatMap fun d => (st.snaps.getD d {}).toList.map (·.1)) ++
      st.writesOf c).eraseDups)
  · rw [if_pos hk]
  · rw [if_neg hk]
    have hnw : p ∉ st.writesOf c := fun hx =>
      hk (List.mem_eraseDups.2 (List.mem_append.2 (.inr hx)))
    have hemp : ∀ d ∈ ds, st.snapAt d p = FRC.empty p := fun d hd =>
      FState.pmap_get_none fun hm => hk (List.mem_eraseDups.2 (List.mem_append.2 (.inl
        (List.mem_flatMap.2 ⟨d, hd, hm⟩))))
    rw [mergeSnaps_empty st p ds hemp, applyOwn_empty st c p hnw]
    simp [PMapF.get]

theorem landMapR_eq {R : Rd2} {st : FState} (h : AfterInv R st) {c : ChangeId}
    (hc : st.changes.contains c = true) {deps : List ChangeId}
    (hds : ∀ d ∈ deps, d ∈ st.main.toList) (p : Path) :
    landMapR R c deps p = (st.landMap c deps).get p := by
  match deps with
  | [d] =>
    show (if p ∈ R.wrt c then applyOwnR R c p (R.snap d p) else R.snap d p) = _
    unfold FState.landMap
    dsimp only
    rw [FState.getD_foldl_insert (fun q => st.applyOwn c q (st.snapAt d q)) p]
    have hsd : R.snap d p = st.snapAt d p :=
      h.agrees.toAgrees.snap d (hds d List.mem_cons_self) p
    by_cases hw : p ∈ R.wrt c
    · rw [if_pos hw, if_pos ((h.agrees.wrt c p hc).1 hw),
        applyOwnR_eq h.agrees h.envIds hc, hsd]
    · rw [if_neg hw, if_neg (fun hx => hw ((h.agrees.wrt c p hc).2 hx)), hsd]
      rfl
  | [] =>
    show applyOwnR R c p (mergeSnapsR R p []) = _
    unfold FState.landMap
    dsimp only
    exact landMap_get_multi h hc [] hds p
  | d :: d' :: ds =>
    show applyOwnR R c p (mergeSnapsR R p (d :: d' :: ds)) = _
    unfold FState.landMap
    dsimp only
    exact landMap_get_multi h hc (d :: d' :: ds) hds p

theorem landHeadR_eq {R : Rd2} {st : FState} (h : AfterInv R st) {c : ChangeId}
    (hc : st.changes.contains c = true) {deps : List ChangeId}
    (hds : ∀ d ∈ deps, d ∈ st.main.toList) (p : Path) :
    landHeadR R c deps p = (st.landHead c deps (st.landMap c deps)).1.get p := by
  unfold landHeadR
  rw [landHead_fst, h.agrees.toAgrees.main, h.agrees.toAgrees.headIs]
  by_cases hi : (headIsOf st.main st.headIs deps c).isSome = true
  · rw [if_pos hi, if_pos hi, landMapR_eq h hc hds]
  · rw [if_neg hi, if_neg hi, FState.headApply_get]
    by_cases hw : p ∈ R.wrt c
    · rw [if_pos hw, if_pos ((h.agrees.wrt c p hc).1 hw), applyOwnR_eq h.agrees h.envIds hc,
        h.agrees.toAgrees.head p]
    · rw [if_neg hw, if_neg (fun hx => hw ((h.agrees.wrt c p hc).2 hx)), h.agrees.toAgrees.head p]

/-- `AfterInv` on the two sides of a record, or the same error. -/
def AfterInvE : Except String Rd2 → Except String FState → Prop
  | .ok R, .ok st => AfterInv R st
  | .error e, .error e' => e = e'
  | _, _ => False

/-- **A landing on the reads is the landing on the state.** -/
theorem rland_inv {R : Rd2} {st : FState} (h : AfterInv R st) (c : ChangeId) :
    AfterInvE (rland R c) (FState.replay st (.land c)) := by
  simp only [rland, FState.replay]
  rw [h.agrees.toAgrees.obj c]
  cases hx : st.changes[c]? with
  | none => rw [land_none_of_changes hx]; exact rfl
  | some o =>
    have hcc : st.changes.contains c = true := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, hx]; rfl
    rw [h.agrees.inMain c]
    cases hm : st.mainSet.contains c with
    | true =>
      rw [land_none_of_main hx hm]
      simp only [hm, ↓reduceIte]
      exact rfl
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, all_congr h.agrees.inMain o.deps]
      cases ha : o.deps.all st.mainSet.contains with
      | false =>
        rw [land_none_of_deps hx ha]
        simp only [ha, Bool.not_false, ↓reduceIte]
        exact rfl
      | true =>
        rw [land_ok hx hm ha]
        simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hds : ∀ d ∈ o.deps, d ∈ st.main.toList := fun d hd =>
          (h.mainSet d).1 (List.all_eq_true.1 ha d hd)
        have hmain : (landState st c o.deps).main.toList = st.main.toList ++ [c] := by
          show (st.main.push c).toList = st.main.toList ++ [c]
          simp
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩
        · exact congrArg (·.push c) h.agrees.toAgrees.main
        · exact h.agrees.toAgrees.storeOrder
        · exact h.agrees.toAgrees.nextId
        · exact h.agrees.toAgrees.nextChange
        · show headIsOf R.main R.headIs o.deps c = (st.landHead c o.deps (st.landMap c o.deps)).2
          rw [landHead_snd, h.agrees.toAgrees.main, h.agrees.toAgrees.headIs]
        · exact congrArg (· ++ [Record.land c]) h.agrees.toAgrees.log
        · exact h.agrees.toAgrees.obj
        · exact h.agrees.toAgrees.hasObj
        · exact h.agrees.toAgrees.writers
        · intro p
          show landHeadR R c o.deps p = (st.landHead c o.deps (st.landMap c o.deps)).1.get p
          exact landHeadR_eq h hcc hds p
        · intro i hi p
          rw [hmain] at hi
          show (if i = c then landMapR R c o.deps p else R.snap i p) = _
          show _ = ((st.snaps.insert c (st.landMap c o.deps)).getD i {}).get p
          rw [FState.snapAt_insert]
          by_cases hic : i = c
          · subst hic; rw [if_pos rfl, if_pos rfl]; exact landMapR_eq h hcc hds p
          · rw [if_neg hic, if_neg (fun hx => hic hx.symm)]
            rcases List.mem_append.1 hi with hi' | hi'
            · exact h.agrees.toAgrees.snap i hi' p
            · exact absurd (List.mem_singleton.1 hi') hic
        · exact h.agrees.toAgrees.op
        · exact h.agrees.toAgrees.anc
        · exact h.agrees.toAgrees.text
        · exact h.agrees.tops
        · exact h.agrees.tids
        · exact h.agrees.lids
        · exact h.agrees.wrt
        · intro i
          show (c == i || R.inMain i) = (st.mainSet.insert c).contains i
          rw [Std.HashSet.contains_insert, h.agrees.inMain i]
        · have hd := land_tidsDom h.tidsDom (land_ok hx hm ha)
          intro i hi
          exact hd i hi
        · exact h.ordMem
        · intro i
          show (st.mainSet.insert c).contains i = true ↔ i ∈ (st.main.push c).toList
          rw [Std.HashSet.contains_insert]
          simp only [Array.toList_push, List.mem_append, List.mem_singleton, Bool.or_eq_true,
            beq_iff_eq, h.mainSet i]
          constructor
          · rintro (rfl | hi)
            · exact .inr rfl
            · exact .inl hi
          · rintro (hi | rfl)
            · exact .inr hi
            · exact .inl rfl
        · exact h.envIds


/-! ### Each key's writers after a submit

`writersIx` folds the store order from the right, so the change a submit
pushes is the first one folded in and ends up last in every key's list it
writes: the reads' lists each grow by at most one id, at the end. -/

/-- The keys a change writes, as `writersIx` reads them off the store. -/
def wkeys (st : FState) (i : ChangeId) : List Path :=
  match st.changes[i]? with
  | some o => (Forge.Thin.expandT o).writes.eraseDups
  | none => []

theorem getD_foldl_insert_self (i : ChangeId) (p : Path) : ∀ (L : List Path), L.Nodup →
    ∀ (m : Std.HashMap Path (List ChangeId)),
      (L.foldl (fun m q => m.insert q (i :: m.getD q [])) m).getD p [] =
        if p ∈ L then i :: m.getD p [] else m.getD p []
  | [], _, m => by simp
  | q :: L, hnd, m => by
    rw [List.foldl_cons,
      getD_foldl_insert_self i p L (List.nodup_cons.1 hnd).2 (m.insert q (i :: m.getD q []))]
    have hq : ∀ y, (m.insert q (i :: m.getD q [])).getD y [] =
        if q = y then i :: m.getD q [] else m.getD y [] := by
      intro y; rw [Std.HashMap.getD_insert]
      by_cases h : q = y
      · simp [h]
      · simp [h]
    rw [hq p]
    by_cases hp : p ∈ L
    · have hpq : q ≠ p := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hp)
      simp [hp, hpq, List.mem_cons]
    · by_cases hpq : p = q
      · subst hpq; simp [hp]
      · simp [hp, hpq, Ne.symm hpq, List.mem_cons]

theorem writersStep_wkeys (st : FState) (i : ChangeId) (m : Std.HashMap Path (List ChangeId))
    (p : Path) : (writersStep st i m).getD p [] =
      if p ∈ wkeys st i then i :: m.getD p [] else m.getD p [] := by
  unfold writersStep wkeys
  cases st.changes[i]? with
  | none => simp
  | some o =>
    simp only
    exact getD_foldl_insert_self i p _ (Mochi.Impl.TreeK.FlattenProof.nodup_eraseDups' _) m

theorem foldr_writersStep_getD (st : FState) (p : Path) :
    ∀ (L : List ChangeId) (m : Std.HashMap Path (List ChangeId)),
      (L.foldr (writersStep st) m).getD p [] =
        (L.foldr (writersStep st) ∅).getD p [] ++ m.getD p []
  | [], m => by simp
  | a :: L, m => by
    rw [List.foldr_cons, List.foldr_cons, writersStep_wkeys, writersStep_wkeys,
      foldr_writersStep_getD st p L m]
    by_cases hc : p ∈ wkeys st a
    · simp [hc]
    · simp [hc]

/-- `writersStep` reads the store only at the change it is recording. -/
theorem foldr_writersStep_congr {st st2 : FState} :
    ∀ (L : List ChangeId), (∀ i ∈ L, st2.changes[i]? = st.changes[i]?) →
      ∀ (m : Std.HashMap Path (List ChangeId)),
        L.foldr (writersStep st2) m = L.foldr (writersStep st) m
  | [], _, _ => rfl
  | a :: L, h, m => by
    rw [List.foldr_cons, List.foldr_cons,
      foldr_writersStep_congr L (fun i hi => h i (List.mem_cons_of_mem a hi)) m]
    unfold writersStep
    rw [h a List.mem_cons_self]

/-! ### A change's ancestors, texts and ops after a submit -/

theorem foldl_congr_fun {α β} {f g : α → β → α} (h : ∀ a b, f a b = g a b) :
    ∀ (l : List β) (a : α), l.foldl f a = l.foldl g a
  | [], _ => rfl
  | b :: l, a => by rw [List.foldl_cons, List.foldl_cons, h a b, foldl_congr_fun h l]

/-- `Env.ancOf` from the reads. -/
def ancOfR (R : Rd) (deps : List ChangeId) : NSet :=
  match deps with
  | [d] => ((R.anc d).getD {}).insert d
  | _ => deps.foldl (fun s d => (((R.anc d).getD {}).foldl (fun s x => s.insert x) s).insert d) {}
theorem ancOfR_eq {R : Rd} {st : FState} (h : R.Agrees st) (deps : List ChangeId) :
    ancOfR R deps = st.env.ancOf deps := by
  have hgen : ∀ (l : List ChangeId) (s : NSet),
      l.foldl (fun s d => (((R.anc d).getD {}).foldl (fun s x => s.insert x) s).insert d) s =
      l.foldl (fun s d => ((st.env.anc.getD d {}).foldl (fun s x => s.insert x) s).insert d) s :=
    foldl_congr_fun (fun s a => by rw [getD_anc h a])
  match deps with
  | [] => exact hgen [] {}
  | [d] =>
    show ((R.anc d).getD {}).insert d = _
    rw [getD_anc h d]
    rfl
  | d :: d' :: ds => exact hgen (d :: d' :: ds) {}

theorem foldr_insert_getElem? {β} : ∀ (l : List (Nat × β)) (m : Std.HashMap Nat β) (x : Nat),
    (l.foldr (fun p m => m.insert p.1 p.2) m)[x]? =
      match l.lookup x with | some v => some v | none => m[x]?
  | [], m, x => rfl
  | (i, b) :: l, m, x => by
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases hx : x = i
    · subst hx; simp
    · have h1 : (i == x) = false := by simp [Ne.symm hx]
      have h2 : (x == i) = false := by simp [hx]
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldr_insert_getElem? l m x

/-- `Env.addOps` as an update of the op lookup: each op in order, under its
own id, with its position. -/
def addOpsG (c : Nat) : Nat → (Nat → Option COp) → List (Nat × Lines.Raw) → (Nat → Option COp)
  | _, g, [] => g
  | i, g, (id, raw) :: ops =>
    addOpsG c (i + 1) (fun y => if id = y then some ⟨id, raw, c, i⟩ else g y) ops

theorem addOpsG_eq (c : Nat) : ∀ (ops : List (Nat × Lines.Raw)) (i : Nat)
    (m : Std.HashMap Nat COp) (g : Nat → Option COp), (∀ y, g y = m[y]?) → ∀ y,
      addOpsG c i g ops y =
        (ops.foldl (fun (mi : Std.HashMap Nat COp × Nat) q =>
          (mi.1.insert q.1 ⟨q.1, q.2, c, mi.2⟩, mi.2 + 1)) (m, i)).1[y]?
  | [], i, m, g, hg, y => hg y
  | (id, raw) :: ops, i, m, g, hg, y => by
    rw [List.foldl_cons]
    refine addOpsG_eq c ops (i + 1) (m.insert id ⟨id, raw, c, i⟩) _ ?_ y
    intro z
    rw [Std.HashMap.getElem?_insert]
    by_cases hz : id = z
    · simp [hz]
    · simp [hz, hg z]

/-- `FState.submit`'s ops, as an update of the op lookup. -/
def opsAfter (o : CObj) (g : Nat → Option COp) : Nat → Option COp :=
  (keysOf o).foldl (fun g p => addOpsG o.id 0 g (lopsOf o p)) g

theorem keys_fold_ops (o : CObj) : ∀ (ks : List Path) (acc : Env × List (Path × List Nat))
    (g : Nat → Option COp), (∀ y, g y = acc.1.ops[y]?) → ∀ y,
      (List.foldl (fun x p =>
        ((x.fst.addOps o.id (lopsOf o p)).fst,
          x.snd ++ [(p, (x.fst.addOps o.id (lopsOf o p)).snd)])) acc ks).1.ops[y]? =
        (ks.foldl (fun g p => addOpsG o.id 0 g (lopsOf o p)) g) y
  | [], acc, g, hg, y => (hg y).symm
  | p :: ks, acc, g, hg, y => by
    simp only [List.foldl_cons]
    refine keys_fold_ops o ks _ _ ?_ y
    intro z
    show addOpsG o.id 0 g (lopsOf o p) z =
      ((lopsOf o p).foldl (fun (mi : Std.HashMap Nat COp × Nat) q =>
        (mi.1.insert q.1 ⟨q.1, q.2, o.id, mi.2⟩, mi.2 + 1)) (acc.1.ops, 0)).1[z]?
    exact addOpsG_eq o.id (lopsOf o p) 0 acc.1.ops g hg z

/-- **The op lookup after a submit.** -/
theorem submit_envOps {st st' : FState} {o : CObj} (hs : st.submit o = some st') (y : Nat) :
    st'.env.ops[y]? = opsAfter o (fun z => st.env.ops[z]?) y := by
  unfold FState.submit at hs
  split at hs
  · cases hs
  · simp only [Option.some.injEq] at hs
    subst hs
    exact keys_fold_ops o (keysOf o) (st.env.addChange o.id o.deps, []) _ (fun z => rfl) y

/-! ### A submit on the reads -/

/-- The tree ops `submit` derives for the change, from the reads. A change with
no tree edits pays nothing for its ancestors' tree op ids (`FState.submit`'s
own `ancTreeLazy`); on Cove almost every change is line edits only. -/
def topsNew (R : Rd2) (o : CObj) : Array Tree.Op :=
  if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
    (treeExp (sortIds ((ancOfR R.toRd o.deps).toList.flatMap R.tids)) (atKey o.edits [])).toArray
  else #[]

/-- The reads after submitting `o` (whose object is at hash `hh`). -/
def Rd2.submitted (R : Rd2) (hh : Cli.Hash) (o : CObj) : Rd2 :=
  { R with
    storeOrder := R.storeOrder.push o.id
    nextId := ((FState.idsOf o).foldl max (R.nextId - 1)) + 1
    nextChange := max R.nextChange (o.id + 1)
    log := R.log ++ [.submit hh]
    obj := fun i => if o.id = i then some o else R.obj i
    writers := fun p =>
      R.writers p ++ (if p ∈ (Forge.Thin.expandT o).writes.eraseDups then [o.id] else [])
    op := opsAfter o R.op
    anc := fun x => if o.id = x then some (ancOfR R.toRd o.deps) else R.anc x
    text := fun x => match o.texts.lookup x with | some b => some b | none => R.text x
    tops := fun i => if o.id = i then topsNew R o else R.tops i
    tids := fun i => if o.id = i then (atKey o.edits []).map (·.id) else R.tids i
    lids := fun i p => if o.id = i then (atKey o.edits p).map (·.id) else R.lids i p
    wrt := fun i =>
      if o.id = i then (if (topsNew R o).isEmpty then [] else [[]]) ++ keysOf o else R.wrt i }

/-- **A submit on the reads**: `FState.replay`'s `.submit` on `Rd2`, with the
object from the mapped objects file. -/
def rsubmit (g : Cli.Hash → Option ByteArray) (R : Rd2) (hh : Cli.Hash) :
    Except String Rd2 := do
  let some o := (g hh).bind (decB cobjB) | throw s!"missing or undecodable object"
  if (R.obj o.id).isSome then throw s!"duplicate change {o.id}"
  pure (R.submitted hh o)

theorem topsNew_eq {R : Rd2} {st st' : FState} {o : CObj} (h : AfterInv R st)
    (F : SubmitFacts st st' o) : topsNew R o = st'.treeOps.getD o.id #[] := by
  have ht : sortIds ((ancOfR R.toRd o.deps).toList.flatMap R.tids) = ancTreeOf st o := by
    unfold ancTreeOf
    rw [addChange_anc, if_pos rfl, ancOfR_eq h.agrees.toAgrees]
    congr 1
    exact Fast.flatMap_congr' (fun a _ => h.agrees.tids a)
  unfold topsNew
  rw [F.treeOps, Std.HashMap.getD_insert_self]
  by_cases hany : (o.edits.any fun e => match e with | .tree .. => true | .line .. => false) = true
  · rw [if_pos hany, ht]
  · rw [if_neg hany, atKey_nil_of_noTree (Bool.eq_false_iff.2 hany)]
    rfl

/-- **Each key's writers after a submit**: the change is appended to the keys
it writes, and nothing else moves. -/
theorem writersIx_submit {R : Rd2} {st st' : FState} {o : CObj} (h : AfterInv R st)
    (F : SubmitFacts st st' o) (hne : ∀ i, i ∈ st.storeOrder.toList → st'.changes[i]? = st.changes[i]?)
    (p : Path) : (writersIx st').getD p [] = (writersIx st).getD p [] ++
      (if p ∈ (Forge.Thin.expandT o).writes.eraseDups then [o.id] else []) := by
  have hwk : wkeys st' o.id = (Forge.Thin.expandT o).writes.eraseDups := by
    unfold wkeys; rw [F.chg_new]
  have hz : (∅ : Std.HashMap Path (List ChangeId)).getD p [] = [] := by simp
  unfold writersIx
  rw [F.storeOrder, Array.foldr_push, ← Array.foldr_toList, ← Array.foldr_toList,
    foldr_writersStep_congr _ hne, foldr_writersStep_getD, Array.foldr_toList,
    writersStep_wkeys, hwk, hz]

/-- **A submit on the reads is the submit on the state.** -/
theorem rsubmit_inv {g : Cli.Hash → Option ByteArray} {R : Rd2} {st : FState}
    (hg : ∀ k, g k = st.objs.get k) (h : AfterInv R st) (hh : Cli.Hash) :
    AfterInvE (rsubmit g R hh) (FState.replay st (.submit hh)) := by
  simp only [rsubmit, FState.replay, ← getObjB_eq, getObjB, hg hh]
  cases hg : (st.objs.get hh).bind (decB cobjB) with
  | none => exact rfl
  | some o =>
    dsimp only
    have hob : R.obj o.id = st.changes[o.id]? := h.agrees.toAgrees.obj o.id
    cases hc : st.changes.contains o.id with
    | true =>
      obtain ⟨o', ho'⟩ := obj_of_contains hc
      rw [submit_none_of hc, hob, ho']
      exact rfl
    | false =>
      obtain ⟨s1, hs⟩ := submit_some_of hc
      have F := submit_facts hs
      have hnew : R.obj o.id = none := by
        rw [hob]
        cases hx : st.changes[o.id]? with
        | none => rfl
        | some o' =>
          rw [Std.HashMap.contains_eq_isSome_getElem?, hx] at hc
          cases hc
      rw [hs, hnew]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hne : ∀ i, i ∈ st.storeOrder.toList → s1.changes[i]? = st.changes[i]? := by
        intro i hi
        refine F.chg_old ?_
        intro he
        rw [he] at hi
        rw [h.ordMem o.id hi] at hc
        cases hc
      have hobjs : s1.objs = st.objs := submit_objs hs
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_⟩
      · exact h.agrees.toAgrees.main.trans F.main.symm
      · exact (congrArg (·.push o.id) h.agrees.toAgrees.storeOrder).trans F.storeOrder.symm
      · show ((FState.idsOf o).foldl max (R.nextId - 1)) + 1 = s1.nextId
        rw [h.agrees.toAgrees.nextId, F.nextId]
      · show max R.nextChange (o.id + 1) = s1.nextChange
        rw [h.agrees.toAgrees.nextChange, F.nextChange]
      · exact h.agrees.toAgrees.headIs.trans F.headIs.symm
      · exact congrArg (· ++ [Record.submit hh]) h.agrees.toAgrees.log
      · intro i
        show (if o.id = i then some o else R.obj i) = s1.changes[i]?
        rw [F.changes, Std.HashMap.getElem?_insert]
        by_cases hi : o.id = i
        · subst hi; simp
        · have hb : (o.id == i) = false := by simp [hi]
          rw [hb, if_neg hi]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact h.agrees.toAgrees.obj i
      · intro k
        show R.hasObj k = (s1.objs.objs.lookup k).isSome
        rw [hobjs]
        exact h.agrees.toAgrees.hasObj k
      · intro p
        show R.writers p ++ _ = (writersIx s1).getD p []
        rw [writersIx_submit h F hne p, h.agrees.toAgrees.writers p]
      · intro p
        show R.head p = s1.head.get p
        rw [F.head]
        exact h.agrees.toAgrees.head p
      · intro i hi p
        show R.snap i p = s1.snapAt i p
        unfold FState.snapAt
        rw [F.snaps]
        rw [F.main] at hi
        exact h.agrees.toAgrees.snap i hi p
      · intro y
        show opsAfter o R.op y = s1.env.ops[y]?
        rw [submit_envOps hs y]
        exact congrArg (fun g => opsAfter o g y) (funext h.agrees.toAgrees.op)
      · intro x
        show (if o.id = x then some (ancOfR R.toRd o.deps) else R.anc x) = s1.env.anc[x]?
        rw [F.anc, Env.addChange, Std.HashMap.getElem?_insert, ancOfR_eq h.agrees.toAgrees]
        by_cases hx : o.id = x
        · subst hx; simp
        · have hb : (o.id == x) = false := by simp [hx]
          rw [hb, if_neg hx]
          exact h.agrees.toAgrees.anc x
      · intro x
        show (match o.texts.lookup x with | some b => some b | none => R.text x) = s1.texts[x]?
        rw [F.texts, foldr_insert_getElem?]
        cases o.texts.lookup x with
        | none => exact h.agrees.toAgrees.text x
        | some b => rfl
      · intro i hi
        show (if o.id = i then topsNew R o else R.tops i) = s1.treeOps.getD i #[]
        by_cases hi' : o.id = i
        · subst hi'; rw [if_pos rfl]; exact topsNew_eq h F
        · have hb : (o.id == i) = false := by simp [hi']
          rw [if_neg hi', F.treeOps, Std.HashMap.getD_insert]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine h.agrees.tops i ?_
          rw [F.changes, Std.HashMap.contains_insert, Bool.or_eq_true] at hi
          exact hi.resolve_left (by simpa using hi')
      · intro i
        show (if o.id = i then (atKey o.edits []).map (·.id) else R.tids i) = s1.treeIds.getD i []
        by_cases hi : o.id = i
        · subst hi; rw [if_pos rfl, F.treeIds, Std.HashMap.getD_insert_self]
        · have hb : (o.id == i) = false := by simp [hi]
          rw [if_neg hi, F.treeIds, Std.HashMap.getD_insert]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact h.agrees.tids i
      · intro i k ks hi
        show (if o.id = i then (atKey o.edits (k :: ks)).map (·.id) else R.lids i (k :: ks)) =
          s1.lineIds i (k :: ks)
        by_cases hi' : o.id = i
        · subst hi'; rw [if_pos rfl]; exact (F.lineIds_new k ks).symm
        · rw [if_neg hi', F.lineIds_old (fun e => hi' e.symm)]
          refine h.agrees.lids i k ks ?_
          rw [F.changes, Std.HashMap.contains_insert, Bool.or_eq_true] at hi
          exact hi.resolve_left (by simpa using hi')
      · intro i p hi
        show (p ∈ (if o.id = i then (if (topsNew R o).isEmpty then [] else [[]]) ++ keysOf o
          else R.wrt i)) ↔ (p ∈ s1.writesOf i)
        by_cases hi' : o.id = i
        · subst hi'
          rw [if_pos rfl]
          unfold FState.writesOf
          rw [← topsNew_eq h F, F.lineOps, Std.HashMap.getD_insert_self]
          simp
        · rw [if_neg hi']
          unfold FState.writesOf
          have hb : (o.id == i) = false := by simp [hi']
          rw [F.treeOps, Std.HashMap.getD_insert, F.lineOps, Std.HashMap.getD_insert]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine h.agrees.wrt i p ?_
          rw [F.changes, Std.HashMap.contains_insert, Bool.or_eq_true] at hi
          exact hi.resolve_left (by simpa using hi')
      · intro i
        show R.inMain i = s1.mainSet.contains i
        rw [F.mainSet]
        exact h.agrees.inMain i
      · have hd := submit_tidsDom h.tidsDom hs
        intro i hi
        exact hd i hi
      · intro i hi
        rw [F.storeOrder, Array.toList_push, List.mem_append] at hi
        rw [F.changes, Std.HashMap.contains_insert, Bool.or_eq_true]
        rcases hi with hi | hi
        · exact .inr (h.ordMem i hi)
        · exact .inl (by simpa using (List.mem_singleton.1 hi).symm)
      · intro i
        show s1.mainSet.contains i = true ↔ i ∈ s1.main.toList
        rw [F.mainSet, F.main]
        exact h.mainSet i
      · have := KeyEnv.submit_ids h.envIds hs
        intro i co hco
        exact this i co hco

/-! ### The batch's objects

`FState.extend` puts the batch's objects into the store before it replays,
refusing a hash that is there with different bytes. On the reads that is an
overlay of the mapped objects file (`putsF`, `putsF_eq`). -/

theorem lookup_inst {β : Type} (k : Cli.Hash) : ∀ (l : List (Cli.Hash × β)),
    l.lookup k = @List.lookup Cli.Hash β instBEqOfDecidableEq k l
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.lookup]
    by_cases hk : k = a
    · subst hk
      rw [show (k == k) = true from by simp,
        show (@BEq.beq _ instBEqOfDecidableEq k k) = true from by simp]
    · rw [show (k == a) = false from by simp [hk],
        show (@BEq.beq _ instBEqOfDecidableEq k a) = false from by simp [hk]]
      exact lookup_inst k l

theorem get_cons_obj (hh : Cli.Hash) (bb : ByteArray) (s : FObjs) (k : Cli.Hash) :
    (⟨(hh, bb) :: s.objs⟩ : FObjs).get k = if hh = k then some bb else s.get k := by
  by_cases hb : hh = k
  · subst hb
    have h1 : (@BEq.beq _ instBEqOfDecidableEq hh hh) = true := by simp
    simp only [FObjs.get, List.lookup, h1]
    simp
  · have h1 : (@BEq.beq _ instBEqOfDecidableEq k hh) = false := by simp [Ne.symm hb]
    simp only [FObjs.get, List.lookup, h1, if_neg hb]

/-- `FObjs.put` of each object, as an overlay of the object lookup; `none` on
a collision, exactly as `FObjs.put` refuses one. -/
def putsF (g : Cli.Hash → Option ByteArray) : List Bytes → Option (Cli.Hash → Option ByteArray)
  | [] => some g
  | b :: bs =>
    match g (objHash b) with
    | some b' => if b'.toList = b then putsF g bs else none
    | none => putsF (fun k => if objHash b = k then some b.toByteArray else g k) bs

/-- `putsF` and the store's puts agree, and refuse together. -/
def PutsFor : Option (Cli.Hash → Option ByteArray) → Option FObjs → Prop
  | some g, some s => ∀ k, g k = s.get k
  | none, none => True
  | _, _ => False

theorem putsF_eq : ∀ (xs : List Bytes) (g : Cli.Hash → Option ByteArray) (s : FObjs),
    (∀ k, g k = s.get k) →
      PutsFor (putsF g xs) (xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) s)
  | [], g, s, hg => hg
  | b :: bs, g, s, hg => by
    simp only [putsF, List.foldlM_cons, FObjs.put, hg (objHash b)]
    cases hk : s.get (objHash b) with
    | some b' =>
      simp only [hk]
      by_cases he : b'.toList = b
      · simp only [he, ↓reduceIte, Option.map_some]
        exact putsF_eq bs g s hg
      · simp only [he, ↓reduceIte]
        exact trivial
    | none =>
      simp only [hk, Option.map_some]
      refine putsF_eq bs _ _ ?_
      intro k
      rw [get_cons_obj]
      by_cases hb : objHash b = k
      · subst hb; simp
      · rw [if_neg hb, if_neg hb]
        exact hg k

/-! ### The reads after a batch -/

/-- One record on the reads. -/
def rafterStep (g : Cli.Hash → Option ByteArray) (R : Rd2) :
    Record Cli.Hash → Except String Rd2
  | .submit hh => rsubmit g R hh
  | .land c => rland R c

theorem rafterStep_inv {g : Cli.Hash → Option ByteArray} {R : Rd2} {st : FState}
    (hg : ∀ k, g k = st.objs.get k) (h : AfterInv R st) (r : Record Cli.Hash) :
    AfterInvE (rafterStep g R r) (FState.replay st r) := by
  cases r with
  | submit hh => exact rsubmit_inv hg h hh
  | land c => exact rland_inv h c

theorem rfold_inv {g : Cli.Hash → Option ByteArray} :
    ∀ (rs : List (Record Cli.Hash)) {R : Rd2} {st : FState}, (∀ k, g k = st.objs.get k) →
      AfterInv R st → AfterInvE (rs.foldlM (rafterStep g) R) (rs.foldlM FState.replay st)
  | [], _, _, _, h => h
  | r :: rs, R, st, hg, h => by
    simp only [List.foldlM_cons, bind, Except.bind]
    have hstep := rafterStep_inv hg h r
    cases hR : rafterStep g R r with
    | error e =>
      cases hst : FState.replay st r with
      | error e' => rw [hR, hst] at hstep; exact hstep
      | ok st' => rw [hR, hst] at hstep; exact hstep.elim
    | ok R' =>
      cases hst : FState.replay st r with
      | error e' => rw [hR, hst] at hstep; exact hstep.elim
      | ok st' =>
        rw [hR, hst] at hstep
        refine rfold_inv rs ?_ hstep
        intro k
        rw [replay_objs' hst]
        exact hg k

/-- **The reads after a batch**: the batch's objects over the mapped objects
file, then its records on the reads. -/
def Rd2.after (R : Rd2) (X : RdX) (xs ys : List Bytes) : Except String Rd2 := do
  let some g := putsF X.objAt xs | throw "hash collision in .mochi/objects"
  let some rs := ys.mapM (Record.codec Codec.bytes).decode | throw "undecodable record in .mochi/log"
  rs.foldlM (rafterStep g) { R with hasObj := fun k => (g k).isSome }

/-- **The reads after a batch stand for the state after it** (`AfterInv`, which
is `Rd2.Agrees` and three facts any batch keeps). -/
theorem after_inv {X : RdX} {R : Rd2} {st : FState} (hX : X.Agrees st) (h : AfterInv R st)
    (xs ys : List Bytes) : AfterInvE (R.after X xs ys) (st.extend xs ys) := by
  have hp := putsF_eq xs X.objAt st.objs hX.objAt
  unfold Rd2.after FState.extend
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  cases hg : putsF X.objAt xs with
  | none =>
    cases hs : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
    | none => simp only [hg, hs]; exact rfl
    | some os => rw [hg, hs] at hp; exact hp.elim
  | some g =>
    cases hs : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
    | none => rw [hg, hs] at hp; exact hp.elim
    | some os =>
      rw [hg, hs] at hp
      simp only [hg, hs]
      cases hy : ys.mapM (Record.codec Codec.bytes).decode with
      | none => simp only [hy]; exact rfl
      | some rs =>
        simp only [hy]
        refine rfold_inv rs (fun k => hp k) ?_
        refine ⟨{ h.agrees with hasObj := fun k => ?_ }, h.tidsDom, h.ordMem, h.mainSet, h.envIds⟩
        show (g k).isSome = (os.objs.lookup k).isSome
        rw [lookup_inst k os.objs]
        exact congrArg Option.isSome (hp k)

/-- The reads of a loaded state carry what any batch keeps. -/
theorem afterInv_of_load {R : Rd2} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) : AfterInv R st where
  agrees := hR
  tidsDom := load_tidsDom (by rw [← loadB_eq]; exact hl)
  ordMem i hi := (I.ordMem i).1 hi
  mainSet i := I.mainSet i
  envIds := I.envWF

/-- **`AfterSoundX`**: for reads of a loaded store with the invariant, the
reads after a batch stand for the state after it, and refuse what extending
refuses, with the same message. -/
theorem after_sound : AfterSoundX (fun X R xs ys => R.after X xs ys) := by
  intro X R st ob lb xs ys hl hI hR hX
  have h := after_inv hX (afterInv_of_load hl hI hR) xs ys
  show ReadsFor2 (R.after X xs ys) (st.extend xs ys)
  cases hA : R.after X xs ys with
  | error e =>
    cases he : st.extend xs ys with
    | error e' => rw [hA, he] at h; exact h
    | ok st' => rw [hA, he] at h; exact h.elim
  | ok R' =>
    cases he : st.extend xs ys with
    | error e' => rw [hA, he] at h; exact h.elim
    | ok st' => rw [hA, he] at h; exact h.agrees

/-- The board's `after_agrees`, on `Rd`: a batch that extends the store gives
reads of the extended store. -/
theorem after_agrees {X : RdX} {R : Rd2} {st st2 : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hX : X.Agrees st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) :
    ∃ R2 : Rd2, R.after X xs ys = .ok R2 ∧ R2.Agrees st2 := by
  have h : ReadsFor2 (R.after X xs ys) (st.extend xs ys) :=
    after_sound X R st ob lb xs ys hl I hR hX
  unfold ReadsFor2 at h
  rw [he] at h
  cases hA : R.after X xs ys with
  | error e => rw [hA] at h; exact h.elim
  | ok R2 => rw [hA] at h; exact ⟨R2, rfl, h⟩

/-- **The reads after a batch, starting from `Rd`**: on a loaded store with the
invariant, `Rd2.ofRd` supplies what `submit` derived (`ofRd_agrees`), so the
daemon's `Rd` is enough to follow a batch. -/
theorem after_ofRd {X : RdX} {R : Rd} {st st2 : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hX : X.Agrees st)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok st2) :
    ∃ R2 : Rd2, (Rd2.ofRd R).after X xs ys = .ok R2 ∧ R2.Agrees st2 :=
  after_agrees hl I (ofRd_agrees I (load_tidsDom (by rw [← loadB_eq]; exact hl)) hR) hX he

/-! ### Back to `Iface`'s shape

`Rd2` is `Rd` with four more reads, so the reads after a batch are reads in
`Iface`'s sense too: `ReadsFor2` gives `ReadsFor` on the `Rd` part. What
`AfterSoundX` adds to `AfterSound` is therefore exactly the premise
`X.Agrees st` -- the one read `Rd` lacks. -/

theorem readsFor_of_readsFor2 {x : Except String Rd2} {y : Except String FState}
    (h : ReadsFor2 x y) : ReadsFor (x.map Rd2.toRd) y := by
  cases x with
  | error e =>
    cases y with
    | error e' => exact h
    | ok st => exact h.elim
  | ok R =>
    cases y with
    | error e' => exact h.elim
    | ok st => exact h.toAgrees

/-- **The reads after a batch, in `Iface`'s `ReadsFor` shape.** -/
theorem after_readsFor {X : RdX} {R : Rd2} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hX : X.Agrees st)
    (xs ys : List Bytes) :
    ReadsFor ((R.after X xs ys).map Rd2.toRd) (st.extend xs ys) :=
  readsFor_of_readsFor2 (after_sound X R st ob lb xs ys hl I hR hX)

end Mochi.Foot
