import Mochi.Foot.UntouchedKeys
import Mochi.Remote.ResolveSidesRd
import Mochi.Remote.ResolveSeen
import Mochi.Remote.ResolveAtomic
import Mochi.Disk.StoreRd
import Mochi.Disk.HeadTab
import Mochi.Foot.Mapped

/-!
# C27-R-client-ux item 1, second half: a one-shot client on the mapped reads

The local client loads the whole store, which C27-R-client-ux measured at about
4.8 GB on a clone of today's production. The daemon's `--mapped` mode does not:
it reads what a request needs through the tables beside `.mochi/objects`. This
is the same reader and the same planner, for a process that answers one command
and exits:

* `clientStore`: P1's and P2's assembled reads (`Mochi.Disk.rdDiskAll`) with the
  raw object read, and nothing else -- no resident key cache, no packed
  columns, no flat prefix table. `clientStore_agrees`: it agrees with the
  loaded state of the files the tables were written from, so it is a reader the
  daemon's own soundness theorems accept.
* `clientSnap`, `loadedSnap`, `clientSnap_rel`: the client's mapped snapshot
  stands in `RelF2` to the loaded snapshot of the same bytes, which is the
  premise `RdMachine.planTableLandU_sound` takes.
* `clientPlan`, `clientPlan_eq`: **the plan a one-shot client computes on the
  mapped reads is the plan the daemon's loaded planner computes on the same
  store** -- `planTableLandU_sound` with an empty key cache and no prefix table,
  both of which that theorem allows.
* `Plan.localActs`, `localActs_agentPlan`, `localActs_perm`: what one process
  does with a plan. `Remote.agentPlan` is a local command's own messages
  (`batchOf (runA ..)`) split by `Remote.serverSide` into the server's half (the
  event log) and the client's; a single process performs both, and the two
  halves together are a permutation of the messages that keeps each half's
  order and touch disjoint files.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

/-! ## The reader -/

/-- `Mochi.Disk.rdDiskAll` with its three scanned tables built on first use.
`rdDisk` itself is cheap -- the change read, the writers, the head and the
texts all go to the mapped tables -- and the three arguments it takes are what
a boot scans the whole store for: the op table, the ancestor index and the
dependency index. A daemon answers many requests and builds them once at boot;
a one-shot client answers one, and `mochi log` needs none of them, `mochi show`
two of the three. Thunks make each one the cost of the first read that needs
it. **`rdDiskLazy_eq`: it is `rdDiskAll` on every store**, by `rfl` -- the only
difference is when the three are evaluated. -/
def rdDiskLazy (D : RdTables) : Rd :=
  let get := changeAtMS D.objects D.index
  let order := D.small.storeOrder.toList
  let writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells
    D.objects D.index (order.drop D.base)
  let O : Thunk OpTable := Thunk.mk fun _ => opTableScan get order
  let A : Thunk (Std.HashMap Nat NSet) := Thunk.mk fun _ => ancIndexScan get order
  let deps : Thunk (Std.HashMap ChangeId (List Nat)) := Thunk.mk fun _ => depIndex get O.get.order
  rdDisk D (fun x => opRd get O.get x) (fun x => ancRd get writers A.get x)
    (fun i p => snapRd get writers D.small.main O.get A.get deps.get i p)

theorem rdDiskLazy_eq (D : RdTables) : rdDiskLazy D = rdDiskAll D := rfl

/-- The reads a one-shot client makes of the mapped tables. -/
def clientStore (D : RdTables) : StoreRd := ⟨rdDiskLazy D, rawObjectRd D⟩

/-- **The client's reads are the loaded state's**, given only the certificate
that the tables were written from these two files. -/
theorem clientStore_agrees {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) :
    (clientStore D).Agrees st := by
  refine ⟨?_, rawObjectRd_eq hl hD⟩
  rw [show (clientStore D).reads = rdDiskAll D from rdDiskLazy_eq D]
  exact rdDiskAll_agrees hl I hD

/-! ## The mapped texts (C31-G7-mapped-indexes)

`workspace status` ends in `readFilesRows`'s `ids.mapM R.text`, and `Disk.textRead`
answers one line id by `ownerOfA` -> the owning change -> `get c` -> a scan of that
change's `texts`. `rdDisk` builds `get` with a one-entry object cache holding the
head, so a status -- which reads every live line, and their owners are spread over
the whole store -- decodes a change per line. Measured on a 1,175-landing clone:
over forty minutes, against 199 ms for the flat prefix table that feeds it.

The mapped daemon does not pay that, because `prepareFootTexts` writes
`.mochi/footprint/text-index` and `Foot.preparedStore` reads line texts out of it.
This is the same read for a one-shot client, kept separate only because the client
needs `rdDiskLazy`'s thunked op columns and `preparedStore` is stated over the eager
`storeRdDiskAll`. Nothing here writes the table: the daemon owns that side.

-/

/-- `clientStore` with the mapped text index in front of its line reads, when the
shell has one that `Disk.verifyTextBytes` accepted. -/
def clientStoreTexts (D : RdTables) (tm : Option Mmap) : StoreRd :=
  match tm with
  | none => clientStore D
  | some t =>
    let R := clientStore D
    {R with reads := {R.reads with text := mappedTextRd D t R.reads.text}}

/-- **It is `clientStore`**, on P5's existing certificate about the table's bytes
(`Foot.TextIndexWritten`), so every statement about the client's reads carries
over unchanged. -/
theorem clientStoreTexts_eq (D : RdTables) (tm : Option Mmap)
    (hT : TextIndexWritten D tm) : clientStoreTexts D tm = clientStore D := by
  cases tm with
  | none => rfl
  | some t =>
    obtain ⟨hx, hf, hn⟩ := hT
    have ho : (clientStore D).reads.obj = changeAtMS D.objects D.index := by
      change readObjectCache _ (makeObjectCache _ _) = _
      exact readObjectCache_eq _ _
    have ht : (clientStore D).reads.text =
        textRead (changeAtMS D.objects D.index) D.small.storeOrder.toList
          D.owners D.mono (ownerSorted D.owners) := by
      change textRead (clientStore D).reads.obj _ _ _ _ = _
      rw [ho]
    show {clientStore D with
      reads := {(clientStore D).reads with
        text := mappedTextRd D t (clientStore D).reads.text}} = clientStore D
    rw [mappedTextRd_eq D t _ ht hx hf hn]

theorem clientStoreTexts_agrees {D : RdTables} {tm : Option Mmap} {ob lb : ByteArray}
    {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb)
    (hT : TextIndexWritten D tm) : (clientStoreTexts D tm).Agrees st := by
  rw [clientStoreTexts_eq D tm hT]
  exact clientStore_agrees hl I hD

#print axioms clientStoreTexts_eq
#print axioms clientStoreTexts_agrees

/-! ## The snapshots -/

/-- The client's mapped snapshot of a clean store: the objects it mapped, no
tail appended since, the log, and the reads above. -/
def clientSnap (D : RdTables) (objects : Thunk ByteArray) (lb : ByteArray) :
    RdMachine.SnapF :=
  ⟨objects, .empty, lb, .ok (clientStore D)⟩

/-- The same snapshot with the mapped text index in front of the line reads. -/
def clientSnapTexts (D : RdTables) (tm : Option Mmap) (objects : Thunk ByteArray)
    (lb : ByteArray) : RdMachine.SnapF :=
  ⟨objects, .empty, lb, .ok (clientStoreTexts D tm)⟩

/-- **It is `clientSnap`**, so `clientSnap_rel`, `clientPlan_eq` and every status
and read statement below apply to it with no further premise. -/
theorem clientSnapTexts_eq (D : RdTables) (tm : Option Mmap) (objects : Thunk ByteArray)
    (lb : ByteArray) (hT : TextIndexWritten D tm) :
    clientSnapTexts D tm objects lb = clientSnap D objects lb := by
  unfold clientSnapTexts clientSnap
  rw [clientStoreTexts_eq D tm hT]

#print axioms clientSnapTexts_eq

/-- The loaded snapshot of the same bytes: what the daemon's planner is stated
over. No client builds it; it exists in the statement only. -/
def loadedSnap (objects : Thunk ByteArray) (lb : ByteArray) : SnapT :=
  ⟨objects, .empty, lb, FState.loadB objects.get lb⟩

theorem loadedSnap_bytes (objects : Thunk ByteArray) (lb : ByteArray) :
    (loadedSnap objects lb).bytes = objects.get := ba_append_empty _

/-- The loaded snapshot of a store that loads is a state with the invariant. -/
theorem invSnap_loadedSnap {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) :
    InvSnap (loadedSnap objects lb) := by
  intro s hs
  rw [loadedSnap, hl] at hs
  cases hs
  exact I

/-- **The client's mapped snapshot stands to the loaded one in `RelF2`.** -/
theorem clientSnap_rel {D : RdTables} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hD : D.Written objects.get lb) :
    RdMachine.RelF2 (clientSnap D objects lb) (loadedSnap objects lb) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · show StoreReadsFor (.ok (clientStore D)) (FState.loadB objects.get lb)
    rw [hl]
    exact clientStore_agrees hl I hD
  · intro s hs
    rw [loadedSnap_bytes]
    rw [loadedSnap, hl] at hs
    cases hs
    exact hl

/-! ## The planner's two allowances -/

/-- An empty key cache answers for nothing, so every read is the reader's. -/
theorem emptyKeyCache_valid (R : Rd) : (⟨{}⟩ : KeyCache).Valid R := by
  intro c m hc
  simp at hc

theorem tabIFor_none (st : FState) : Mochi.Impl.Fast.TabIFor st none := by
  intro t ht
  cases ht

/-! ## The plan -/

/-- The plan a one-shot client computes for a request, on the mapped reads:
the daemon's own mapped stack with no prefix table and an empty key cache --
`planTableLandKeysU`, then the atomic-resolve guard, the resolve's re-read of
what the landings it names read, and the conflict-sides and hint policy. -/
def clientPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  ResolveSidesRd.addB req S.rd
    (ResolveSeen.reads req S.rd
      (ResolveAtomic.guardB req
        (RdMachine.planTableLandKeysU none ⟨{}⟩ prov rows now req S)))

/-- The same stack over the loaded state, which is what the daemon runs in
loaded mode. No client builds it; it exists in the statement only. -/
def loadedPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (T : SnapT) (st : FState) : Plan :=
  ResolveSides.addB req (Thunk.pure (.ok st))
    (ResolveSeen.loaded req (Thunk.pure (.ok st))
      (ResolveAtomic.guardB req
        (RepairGate.guardB req T (mkOfGTU prov rows none none now req T))))

/-- `ResolveSidesRd.addB` on the mapped reads is `ResolveSides.addB` on the
state they agree with (`add_eq`, one case apart). -/
theorem addB_reads_eq {D : StoreRd} {st : FState} (hD : D.Agrees st) (I : st.Inv)
    (req : ReqB) (p : Plan) :
    ResolveSidesRd.addB req (.ok D) p = ResolveSides.addB req (Thunk.pure (.ok st)) p := by
  cases req with
  | other r => rfl
  | agent cmd inp => exact ResolveSidesRd.add_eq cmd (bl inp.base) inp.files D st hD I p

/-- **The client's mapped plan is the daemon's loaded plan on the same store.**
Everything it rests on is the daemon's: `planTableLandKeysU_sound` with the
client's reader discharging its `RelF2` premise (`clientSnap_rel`) and its two
allowances discharged by the empty cache and the absent table, then
`ResolveSeen.reads_eq_loaded` and `add_eq` for the two post-policies that read. -/
theorem clientPlan_eq {D : RdTables} {objects : Thunk ByteArray} {lb : ByteArray} {st : FState}
    (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv) (hD : D.Written objects.get lb)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    clientPlan prov rows now req (clientSnap D objects lb) =
      loadedPlan prov rows now req (loadedSnap objects lb) st := by
  have hA : (clientStore D).Agrees st := clientStore_agrees hl I hD
  have hrd : (clientSnap D objects lb).rd = .ok (clientStore D) := rfl
  unfold clientPlan loadedPlan
  rw [hrd, addB_reads_eq hA I, ResolveSeen.reads_eq_loaded hA,
    RdMachine.planTableLandKeysU_sound none ⟨{}⟩ prov rows now req _ _
      (clientSnap_rel hl I hD) (invSnap_loadedSnap hl I)
      (fun D' _ => emptyKeyCache_valid D'.reads) (fun s _ => tabIFor_none s)]

/-! ## The plan with the flat prefix table (C31-G7-mapped-indexes)

`planTableLandKeysU`'s first argument is the flat prefix table, and `clientPlan`
passes `none`: the client planned every request without it, so `workspace new`'s
checkout flattened each of the head's live files one at a time
(`Direct.checkoutItemsTab` reads them from the table when it has one, and only
the daemon passed one), and `conflicts` did the same through `Repo.files`.
Measured on the 1,175-landing clone under a 4 GB cap, with the table persisted
but not passed: `workspace new` 20+ minutes, `conflicts` over 45. The table is
the one `Shell.FootRead.flatTab` reads from `.mochi/footprint`.

`clientPlan` itself is untouched -- this is the same stack with the table
threaded, and `clientPlanTab_none` says they agree where no table is given. -/

def clientPlanTab (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  ResolveSidesRd.addB req S.rd
    (ResolveSeen.reads req S.rd
      (ResolveAtomic.guardB req
        (RdMachine.planTableLandKeysU tab ⟨{}⟩ prov rows now req S)))

theorem clientPlanTab_none (prov rows now req S) :
    clientPlanTab none prov rows now req S = clientPlan prov rows now req S := rfl

/-- **The client's plan with the table is the loaded plan**, on the table being
one the state's own flattenings agree with (`Fast.TabIFor`), which is what
`Shell.FootRead.flatTab`'s rows certify. -/
theorem clientPlanTab_eq {D : RdTables} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (tab : Option TabI) (hT : Mochi.Impl.Fast.TabIFor st tab)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    clientPlanTab tab prov rows now req (clientSnap D objects lb) =
      loadedPlan prov rows now req (loadedSnap objects lb) st := by
  have hA : (clientStore D).Agrees st := clientStore_agrees hl I hD
  have hrd : (clientSnap D objects lb).rd = .ok (clientStore D) := rfl
  unfold clientPlanTab loadedPlan
  rw [hrd, addB_reads_eq hA I, ResolveSeen.reads_eq_loaded hA,
    RdMachine.planTableLandKeysU_sound tab ⟨{}⟩ prov rows now req _ _
      (clientSnap_rel hl I hD) (invSnap_loadedSnap hl I)
      (fun D' _ => emptyKeyCache_valid D'.reads)
      (fun s hs => by
        rw [loadedSnap, hl] at hs
        cases hs
        exact hT)]

#print axioms clientPlanTab_eq

/-! ## What one process does with a plan -/

/-- A plan performed by a single process: the server's own messages and then
the client's. `Remote.agentPlan` splits a local command's messages by
`Remote.serverSide`; a local client is both halves. -/
def _root_.Mochi.Remote.Plan.localActs (cmd : ACmd) (p : Plan) : List Action :=
  p.server ++ Remote.clientActs cmd (some p.reply)

/-- Splitting a list by a predicate and putting the halves back keeps every
element, so the two halves of a plan are the command's own messages. -/
theorem filter_split_perm {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p ++ l.filter (fun x => !p x)).Perm l
  | [] => .refl _
  | a :: as => by
    have ih := filter_split_perm p as
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)

/-- **The two halves of an agent command's plan are its own messages.** -/
theorem localActs_agentPlan (now : Nat) (cmd : ACmd) (inp : Input) (o l : Bytes)
    (hok : Remote.clientOk cmd
      ((Crash.batchOf (runA cmd { inp with now := now } o l)).2.filter Remote.clientSide) = true) :
    (Remote.agentPlan now cmd inp o l).localActs cmd =
      (Crash.batchOf (runA cmd { inp with now := now } o l)).2.filter Remote.serverSide ++
        (Crash.batchOf (runA cmd { inp with now := now } o l)).2.filter Remote.clientSide := by
  unfold Plan.localActs Remote.agentPlan Remote.clientActs
  simp only [hok, ↓reduceIte]

/-- And they are a permutation of them: nothing is dropped and nothing added. -/
theorem localActs_perm (now : Nat) (cmd : ACmd) (inp : Input) (o l : Bytes)
    (hok : Remote.clientOk cmd
      ((Crash.batchOf (runA cmd { inp with now := now } o l)).2.filter Remote.clientSide) = true) :
    ((Remote.agentPlan now cmd inp o l).localActs cmd).Perm
      (Crash.batchOf (runA cmd { inp with now := now } o l)).2 := by
  rw [localActs_agentPlan now cmd inp o l hok]
  exact filter_split_perm Remote.serverSide _

/-- The server's half is exactly the messages that append to the event log, and
the client's half is exactly the rest, so performing one half and then the other
never reorders two messages that touch the same file. -/
theorem server_half_appendAfter (msgs : List Action) :
    ∀ a ∈ msgs.filter Remote.serverSide, ∃ f b, a = .appendAfter f b := by
  intro a ha
  have h := (List.mem_filter.1 ha).2
  cases a <;> simp only [Remote.serverSide, Bool.false_eq_true] at h
  exact ⟨_, _, rfl⟩

theorem client_half_not_appendAfter (msgs : List Action) :
    ∀ a ∈ msgs.filter Remote.clientSide, ∀ f b, a ≠ .appendAfter f b := by
  intro a ha f b h
  have hc := (List.mem_filter.1 ha).2
  subst h
  simp only [Remote.clientSide, Remote.serverSide, Bool.not_true, Bool.false_eq_true] at hc

#print axioms clientStore_agrees
#print axioms clientSnap_rel
#print axioms invSnap_loadedSnap
#print axioms emptyKeyCache_valid
#print axioms clientPlan_eq
#print axioms localActs_agentPlan
#print axioms localActs_perm
#print axioms server_half_appendAfter
#print axioms client_half_not_appendAfter

/-! ## `mochi show` and `mochi log` on the mapped reads

These two are not agent commands: the shell answers them from the loaded state
(`Fast.runCA`). Both read very little of it -- `log` the change list, `show` the
head's tree and one file's lines -- and the mapped reader already answers
exactly those (`readHead_eq`: `readHead R` is `ReadView.of st.headView`).
-/

/-- `FState.showView` reads a view only through its tree and its files' lines,
which is what `ReadView` holds. -/
def showFiles (files : List (Tree.Inode × List String))
    (lines : Nat → Option (List (Nat × Bytes))) (path : Option String) : List Action :=
  match path with
  | none => files.map fun (f, p) => match lines f with
    | some _ => say s!"{pathStr p}\n"
    | none => say s!"{pathStr p}  CONFLICT\n"
  | some q => match files.find? (pathStr ·.2 == q) with
    | none => [.err s!"no file {q}\n"]
    | some (f, _) => match lines f with
      | some ls => [.out (joinLines (ls.map (·.2)))]
      | none => [.err s!"{q} is conflicted\n"]

def showReadView (V : ReadView) (path : Option String) : List Action :=
  match TreeK.flatten ⟨V.tree⟩ with
  | none => [.err "CONFLICT in the tree\n"]
  | some t => showFiles (liveFiles V.tree t) V.lines path

/-- **It is `FState.showView` on that view.** -/
theorem showReadView_of (v : FView) (path : Option String) :
    showReadView (ReadView.of v) path = FState.showView v path := rfl

/-- The head's reads of one key, through the reader restricted to that key
(`keyReads`: the key's writers' ops indexed, the rest of the reader unchanged).
`keyReads_eq` says the restricted reader IS the reader, so this changes no
answer; what it changes is that a file's op lookups are served from its own
key's index instead of falling back to a decode of the owning change for every
op, which on a 140 MB clone is the difference between seconds and minutes. -/
def readHeadKeys (R : Rd) : ReadView :=
  ⟨((keyReads R treePath).head treePath).treeOps.toList,
   fun f => let K := keyReads R (fileKey f); readLines K (K.head (fileKey f))⟩

theorem readHeadKeys_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) :
    readHeadKeys R = readHead R := by
  unfold readHeadKeys readHead
  simp only [keyReads_eq hi hR]

/-- `mochi show [PATH]` on the mapped reads. -/
def showRd (R : Rd) (path : Option String) : List Action := showReadView (readHeadKeys R) path

/-- **`showRd` is what `mochi show` prints from the loaded state.** -/
theorem showRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (hi : st.Inv) (path : Option String) :
    showRd R path = FState.showView st.headView path := by
  rw [showRd, readHeadKeys_eq hR hi, readHead_eq hR hi, showReadView_of]

/-- `mochi show [PATH]` with the head's live files read from the table beside the
store (`Disk.headFilesTab`) instead of flattened from the head's tree, which on a
clone of today's production costs 1.5 GB. The file's own lines still come from
the reader, restricted to that file's key. -/
def showRdTab (tab : Option (List (Tree.Inode × List String))) (R : Rd) (path : Option String) :
    List Action :=
  match headFilesTab tab R with
  | none => [.err "CONFLICT in the tree\n"]
  | some fs =>
    showFiles fs (fun f => let K := keyReads R (fileKey f); readLines K (K.head (fileKey f))) path

/-- **`showRdTab` is what `mochi show` prints from the loaded state**, given only
that the table holds the head's live files. -/
theorem showRdTab_eq {tab : Option (List (Tree.Inode × List String))} {R : Rd} {st : FState}
    (hR : R.Agrees st) (hi : st.Inv)
    (h : ∀ fs, tab = some fs → headFilesOf R = some fs) (path : Option String) :
    showRdTab tab R path = FState.showView st.headView path := by
  rw [← showRd_eq hR hi path, showRd, readHeadKeys, showReadView, showRdTab,
    headFilesTab_eq h, headFilesOf, keyReads_eq hi hR]
  dsimp only [treePath]
  cases TreeK.flatten { ops := (R.head []).treeOps.toList } <;> rfl

/-- `mochi log` on the mapped reads: the landed changes, in main's order. -/
def showLogRd (R : Rd) : List Action :=
  R.main.toList.filterMap fun i => (R.obj i).map fun c =>
    say s!"change {c.id} deps {c.deps} by {c.info.agent} {c.info.intent} ({c.edits.length} edits)\n"

/-- **`showLogRd` is what `mochi log` prints from the loaded state.** -/
theorem showLogRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) : showLogRd R = FState.showLog st := by
  unfold showLogRd FState.showLog
  rw [hR.main, show R.obj = fun i => st.changes[i]? from funext hR.obj]

/-- `mochi log` needs only main and the change read, which `rdDisk` answers
from the mapped tables: no scanned table is forced. -/
theorem showLogRd_rdDiskLazy (D : RdTables) :
    showLogRd (rdDiskLazy D) = showLogRd (rdDiskAll D) := by rw [rdDiskLazy_eq]

#print axioms rdDiskLazy_eq
#print axioms showLogRd_rdDiskLazy
#print axioms showReadView_of
#print axioms readHeadKeys_eq
#print axioms showRd_eq
#print axioms showRdTab_eq
#print axioms showLogRd_eq

end Mochi.Foot
