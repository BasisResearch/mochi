import Mochi.Remote.CliRead
import Mochi.Foot.ClientPlan

/-! The binary/text CLI endpoints on the same mapped reads as `showRd` and
`showLogRd`. Their remote formats differ from the local action renderers. -/
namespace Mochi.Foot.CliReadRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote
open Mochi.Forge

def objects (R : Rd) : List CObj := R.storeOrder.toList.filterMap R.obj

theorem objects_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    objects R = LogF.objsOf st := by
  unfold objects LogF.objsOf
  rw [h.storeOrder, show R.obj = fun i => st.changes[i]? from funext h.obj]

def logText (R : Rd) (n : Nat) : String :=
  let os := objects R
  let merges := Std.HashSet.ofList ((os.filter LogF.cIsMerge).map (·.id))
  let landed := Std.HashSet.ofList R.main.toList
  String.join (((os.filter fun o => !merges.contains o.id && landed.contains o.id).reverse.take n).map
    fun o => CliLoaded.objectLine o ++ "\n")

theorem logText_eq {R : Rd} {st : FState} (h : R.Agrees st) (n : Nat) :
    logText R n = CliLoaded.logText n st := by
  simp only [logText, CliLoaded.logText, objects_eq h, h.main]

/-- Keep only matching metadata during the first pass; never retain all
decoded file bodies just to display a few log rows. -/
def mergeIds (R : Rd) : List Nat :=
  R.storeOrder.toList.filterMap fun i => do
    let o ← R.obj i
    if LogF.cIsMerge o then some o.id else none

theorem filterMap_select {α β : Type} (get : Nat → Option α) (keep : α → Bool)
    (render : α → β) (ids : List Nat) :
    (ids.filterMap fun i => do
      let o ← get i
      if keep o then some (render o) else none) =
      ((ids.filterMap get).filter keep).map render := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases h : get i with
    | none => simp [h]; exact ih
    | some o => cases hk : keep o <;> simp [h, hk] <;> exact ih

theorem mergeIds_eq (R : Rd) :
    mergeIds R = ((objects R).filter LogF.cIsMerge).map (·.id) :=
  filterMap_select R.obj LogF.cIsMerge (·.id) _

def takeMap {α : Type} (get : Nat → Option α) : Nat → List Nat → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, i :: ids => match get i with
    | none => takeMap get (n + 1) ids
    | some a => a :: takeMap get n ids

theorem takeMap_eq {α : Type} (get : Nat → Option α) (ids : List Nat) (n : Nat) :
    takeMap get n ids = (ids.filterMap get).take n := by
  induction ids generalizing n with
  | nil => cases n <;> rfl
  | cons i ids ih =>
    cases n with
    | zero => rfl
    | succ n => cases h : get i <;> simp [takeMap, h, ih]

def logTextStreaming (R : Rd) (n : Nat) : String :=
  let merges := Std.HashSet.ofList (mergeIds R)
  let landed := Std.HashSet.ofList R.main.toList
  String.join (takeMap (fun i => do
    let o ← R.obj i
    if !merges.contains o.id && landed.contains o.id then
      some (CliLoaded.objectLine o ++ "\n") else none) n R.storeOrder.toList.reverse)

theorem logTextStreaming_eq (R : Rd) (n : Nat) : logTextStreaming R n = logText R n := by
  simp only [logTextStreaming, takeMap_eq, List.filterMap_reverse, filterMap_select,
    mergeIds_eq, logText, objects, List.map_take, List.map_reverse]

@[csimp] theorem logText_eq_streaming : @logText = @logTextStreaming := by
  funext R n
  exact (logTextStreaming_eq R n).symm

def source (R : Rd) : Repo.Src :=
  ⟨[], R.main.toList, fun f =>
    ReplyRd.flat (keyReads R (fileKey f)) (R.head (fileKey f)).asLines,
    (R.head treePath).treeOps.toList, fun x => (R.text x).map (·.toList)⟩

theorem source_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) :
    source R = LogF.srcH st := by
  unfold source LogF.srcH
  simp only [keyReads_eq I h, ReplyRd.flat_eq h, h.main, h.head, h.text]

def raw (R : Rd) (p : String) : Option ByteArray := do
  let f ← Api.resolve (source R) p
  let b ← Views.rawOf (source R) f
  pure b.toByteArray

/-- `raw` with the source and its flattening HANDED IN, so one request builds each once.

`mochi show PATH` is the read agents call most and it cost 2.4 s on production to return
8 KB, because `reply`'s `.raw` arm said `source R` three times and `Repo.files` twice: the
guard built main's whole directory-tree flattening to test `isNone` and threw it away, and
`raw` built it again inside `Api.resolve`. Both are O(every file at head) -- 4,473 of them
-- and `source R` is not free either: its `treeOps` field is the head TREE RECORD, which is
the single biggest item on the read side (SPEED-tree-past-shared-tail). That is why the
cost tracked neither the file nor its size, and why a path that does not exist was the
SLOWEST of five measured: `find?` stops at the first match, so a missing file scans every
entry. -/
def rawIn (src : Repo.Src) (fs : List (Nat × List String)) (p : String) : Option ByteArray := do
  let f ← (fs.find? (pathStr ·.2 == p)).map (·.1)
  let b ← Views.rawOf src f
  pure b.toByteArray

theorem rawIn_eq {R : Rd} {fs : List (Nat × List String)} (h : Repo.files (source R) = some fs)
    (p : String) : rawIn (source R) fs p = raw R p := by
  unfold rawIn raw Api.resolve
  rw [h]
  rfl

theorem raw_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (p : String) :
    raw R p = CliLoaded.raw st p := by
  simp only [raw, CliLoaded.raw, source_eq h I]

/-- `none` delegates change details to the existing compatibility route. -/
def reply (R : Rd) : CliRead.Target → Option ByteArray
  | .change _ => none
  | .log n => some (responseB 200 "application/octet-stream"
      (CliRead.displayLog (logText R n)).toUTF8)
  | .raw p => some (
      -- ONE source and ONE flattening per request; `rawIn_eq` says this is `raw R p`.
      let src := source R
      match Repo.files src with
      | none => responseB 500 "text/plain" "main has no directory-tree flattening\n".toUTF8
      | some fs => match rawIn src fs p with
        | none => responseB 404 "text/plain" "no readable file or change\n".toUTF8
        | some b => responseB 200 "application/octet-stream" b)

/-- `reply` with the published generation's live file paths handed in.

The loaded route has had this for a while (`CliRead.replyPaths`, cached per generation in
`serveCliRead`); the footprint route -- the one production runs -- did not, so it flattened
all of main on every `mochi show PATH`. The flattening is a function of the generation and
the generation is immutable, so once per generation is once too often already.

`fs = none` keeps meaning "main has no directory-tree flattening", exactly as the guard in
`reply` does, so a generation whose tree does not flatten still answers 500 rather than 404. -/
def replyPaths (R : Rd) (fs : Option (List (Nat × List String))) :
    CliRead.Target → Option ByteArray
  | .change _ => none
  | .log n => some (responseB 200 "application/octet-stream"
      (CliRead.displayLog (logText R n)).toUTF8)
  | .raw p => some (match fs with
      | none => responseB 500 "text/plain" "main has no directory-tree flattening\n".toUTF8
      | some xs => match rawIn (source R) xs p with
        | none => responseB 404 "text/plain" "no readable file or change\n".toUTF8
        | some b => responseB 200 "application/octet-stream" b)

/-- Handing in THIS generation's paths is the same reply. The hypothesis is what a
publication satisfies by construction, and it is the whole licence for the cache. -/
theorem replyPaths_eq {R : Rd} {fs : Option (List (Nat × List String))}
    (h : fs = Repo.files (source R)) (t : CliRead.Target) : replyPaths R fs t = reply R t := by
  subst h
  cases t <;> rfl

theorem reply_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (t : CliRead.Target) (b : ByteArray) (hb : reply R t = some b) :
    b = CliRead.reply (.ok st) t := by
  cases t with
  | change i => simp [reply] at hb
  | log n =>
    simp only [reply, logText_eq h, Option.some.injEq] at hb
    subst b
    rfl
  | raw p =>
    -- The arm now shares one flattening, so it is a `match` on it rather than an `if`;
    -- `rawIn_eq` puts each branch back to the `raw R p` the loaded reply uses.
    simp only [reply] at hb
    cases hf : Repo.files (source R) with
    | none =>
      rw [hf] at hb
      simp only [Option.some.injEq] at hb
      subst b
      simp only [CliRead.reply, CliRead.replyWith, ← source_eq h I, hf]
      rfl
    | some fs =>
      rw [hf] at hb
      simp only [Option.some.injEq, rawIn_eq hf] at hb
      subst b
      simp only [CliRead.reply, CliRead.replyWith, ← source_eq h I, hf, Bool.true_and,
        Option.isNone_some, Bool.false_eq_true, if_false, raw_eq h I]
      rfl

#print axioms objects_eq
#print axioms logText_eq
#print axioms mergeIds_eq
#print axioms takeMap_eq
#print axioms logTextStreaming_eq
#print axioms logText_eq_streaming
#print axioms source_eq
#print axioms raw_eq
#print axioms rawIn_eq
#print axioms replyPaths_eq
#print axioms reply_eq
end Mochi.Foot.CliReadRd
