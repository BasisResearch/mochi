import Mochi.Hot.BootFlatLinks

open Mochi Mochi.Lines Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-! Compare complete replay state and flags against the explicit old growth
loader. Entry-point compiler rewrites cannot replace that reference. -/
def mapSame {α β : Type} [BEq α] [Hashable α]
    (same : β → β → Bool) (a b : Std.HashMap α β) : Bool :=
  a.size == b.size && a.toList.all fun (k,v) =>
    match b[k]? with | some w => same v w | none => false

def setSame {α : Type} [BEq α] [Hashable α] (a b : Std.HashSet α) : Bool :=
  a.size == b.size && a.toList.all b.contains

def linesSame (a b : FL) : Bool :=
  a.opsRev == b.opsRev && a.has.toList == b.has.toList && a.verts.toList == b.verts.toList &&
  a.edgesRev == b.edgesRev && a.inc.toList == b.inc.toList && a.dead.toList == b.dead.toList &&
  a.dels.toList == b.dels.toList

def frcSame : FRC → FRC → Bool
  | .tree a ah, .tree b bh => decide (a = b) && setSame ah bh
  | .lines a, .lines b => linesSame a b
  | _,_ => false

def stateSame (a b : FState) : Bool :=
  a.objs.objs.map (fun (h,bs) => (h,bs.toList)) == b.objs.objs.map (fun (h,bs) => (h,bs.toList)) &&
  writeRecords Codec.bytes a.log == writeRecords Codec.bytes b.log &&
  mapSame (fun x y => x.id == y.id && decide (x.raw = y.raw) && x.chg == y.chg && x.pos == y.pos)
    a.env.ops b.env.ops &&
  mapSame (fun x y => x.toList == y.toList) a.env.anc b.env.anc &&
  mapSame (fun x y => cobjC.enc x == cobjC.enc y) a.changes b.changes &&
  mapSame (fun x y => decide (x = y)) a.treeOps b.treeOps &&
  mapSame (· == ·) a.treeIds b.treeIds && mapSame (· == ·) a.lineOps b.lineOps &&
  a.storeOrder == b.storeOrder && a.main == b.main && setSame a.mainSet b.mainSet &&
  mapSame (mapSame frcSame) a.snaps b.snaps && mapSame frcSame a.head b.head &&
  a.headIs == b.headIs && mapSame (fun x y => x.toList == y.toList) a.texts b.texts &&
  a.nextId == b.nextId && a.nextChange == b.nextChange

def resultSame (a b : Except String (FState × List (ChangeId × List Flag))) : Bool :=
  match a,b with
  | .error x,.error y => x == y
  | .ok (st,rows),.ok (old,oldRows) => stateSame st old && decide (rows = oldRows)
  | _,_ => false

def wire (changes : List CObj) (records : Option (List (Record Hash)) := none) : ByteArray × ByteArray :=
  let encoded := changes.map fun o => cobjC.enc o
  let rs := records.getD ((changes.zip encoded).flatMap fun (o,bs) => [.submit (objHash bs),.land o.id])
  (framesB (encoded.map List.toByteArray), (writeRecords Codec.bytes rs).toByteArray)

def first : CObj := ⟨1,[],[],⟨"docs-check","base"⟩,
  [.tree 1 (.mk .root "f" .file), .line "f" ["1"] 2 (.ins .start .stop),
   .tree 3 (.mk .root "g" .file), .line "f" ["3"] 4 (.ins .start .stop)],[]⟩

def forkBase : List CObj := [first,
  ⟨2,[1],[],⟨"docs-check","f branch"⟩,[.line "f" ["1"] 5 (.ins (.atom 2) .stop)],[]⟩,
  ⟨3,[1],[],⟨"docs-check","g fork"⟩,[.line "f" ["3"] 6 (.ins (.atom 4) .stop)],[]⟩,
  ⟨4,[2],[],⟨"docs-check","seed f after fork"⟩,[.line "f" ["1"] 7 (.ins (.atom 5) .stop)],[]⟩]

def extend (choices : List Nat) : List CObj := Id.run do
  let mut out := forkBase
  let mut f := 4
  let mut g := 3
  let mut last := 4
  let mut fline := 7
  let mut gline := 6
  for (choice,j) in choices.zipIdx do
    let cid := j+5
    let oid := j+8
    let other := choice % 2 == 1
    let parent := if other then g else f
    let line := if other then gline else fline
    let deps := if choice / 2 % 3 == 0 then [parent] else
      if choice / 2 % 3 == 1 then [last] else [1]
    let raw : Raw := if choice < 6 then .ins (.atom line) .stop else
      if choice < 8 then .del line else
      if choice < 10 then .ins .stop .start else .del 9999
    let key := if other then "3" else "1"
    out := out ++ [⟨cid,deps,[],⟨"docs-check","delta"⟩,[.line "f" [key] oid raw],[]⟩]
    if other then
      g := cid
      if choice < 6 then gline := oid
    else
      f := cid
      if choice < 6 then fline := oid
    last := cid
  return out

def schedules : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (schedules n).flatMap fun xs => (List.range 12).map (xs ++ [·])

structure Counts where
  steps : Nat := 0
  hits : Nat := 0
  refused : Nat := 0
  unrelated : Nat := 0
  linear : Nat := 0
  unhealthy : Nat := 0
  certErrors : Nat := 0
  deriving Repr

def inspect (cache : Std.HashMap Hash ByteArray) :
    (rs : List (Record Hash)) → (p : Boot) → p.1.SnapsHave → FlatLinks → Counts → Counts
  | [],_,_,_,counts => counts
  | r::rs,p,hs,memo,counts => Id.run do
    let mut counts := {counts with steps := counts.steps+1}
    match r with
    | .submit h =>
      if memo.healthy && !(cache[h]?.bind cobjB.decode).any (docSubmitOK p.1) then
        counts := {counts with unhealthy := counts.unhealthy+1}
    | .land h =>
      for path in p.1.writesOf h do
        if let some doc := memo.docs[path]? then
          if (headLinksCandidate p.1 h path doc).isSome then
            counts := {counts with hits := counts.hits+1}
            if p.1.headIs.isSome then counts := {counts with linear := counts.linear+1}
            if !p.1.frontier.all (p.1.env.anc.getD h {}).contains then
              counts := {counts with unrelated := counts.unrelated+1}
          else counts := {counts with refused := counts.refused+1}
    match hn : bootLinksStep true cache p hs memo r with
    | .error _ => return counts
    | .ok (q,saved) =>
      if saved.healthy then
        for (path,d) in saved.docs.toList do
          if FL.flatten q.1.env (q.1.head.get path).asLines != some d.refs.read then
            counts := {counts with certErrors := counts.certErrors+1}
      return inspect cache rs q (bootLinksStep_snapsHave true cache p hs memo r hn) saved counts

def verifyBytes (ob lb : ByteArray) : Nat :=
  ([false,true].filter fun anc =>
    !resultSame (loadRowsLinksB anc ob lb) (loadRowsGrowthB anc ob lb)).length

def inspectChanges (cs : List CObj) (counts : Counts) : Counts :=
  let encoded := cs.map fun o => (objHash (cobjC.enc o),(cobjC.enc o).toByteArray)
  let os : FObjs := ⟨encoded⟩
  let cache := objectHashCache os.objs
  let rs := (cs.zip encoded).flatMap fun (o,p) => [.submit p.1,.land o.id]
  inspect cache rs ({(default : FState) with objs := os},{},#[])
    (FState.snapsHave_default os) {} counts

def main : IO UInt32 := do
  let mut errors := 0
  let mut cases := 0
  let mut counts : Counts := {}
  for xs in schedules 3 do
    let cs := extend xs
    let (ob,lb) := wire cs
    errors := errors + verifyBytes ob lb
    cases := cases+2
    counts := inspectChanges cs counts
  let linearCS : List CObj := [first,
    ⟨2,[1],[],⟨"links-check","linear insert"⟩,[.line "f" ["1"] 5 (.ins (.atom 2) .stop)],[]⟩,
    ⟨3,[2],[],⟨"links-check","linear insert"⟩,[.line "f" ["1"] 6 (.ins (.atom 5) .stop)],[]⟩,
    ⟨4,[3],[],⟨"links-check","empty g"⟩,[.line "f" ["3"] 7 (.del 4)],[]⟩,
    ⟨5,[4],[],⟨"links-check","delete f"⟩,[.line "f" ["1"] 8 (.del 2)],[]⟩,
    ⟨6,[5],[],⟨"links-check","insert f"⟩,[.line "f" ["1"] 9 (.ins .start (.atom 5))],[]⟩,
    ⟨7,[6],[],⟨"links-check","insert into empty g"⟩,[.line "f" ["3"] 10 (.ins .start .stop)],[]⟩]
  for n in List.range (linearCS.length+1) do
    let cs := linearCS.take n
    let (ob,lb) := wire cs
    errors := errors + verifyBytes ob lb
    cases := cases+2
    counts := inspectChanges cs counts
  let bad : List CObj := [
    ⟨5,[4],[],⟨"docs-check","old ID overwrite"⟩,[.line "f" ["1"] 2 (.del 7)],[]⟩,
    ⟨5,[4],[],⟨"docs-check","duplicate fresh IDs"⟩,
      [.line "f" ["1"] 8 (.ins .start .stop),.line "f" ["1"] 8 (.del 7)],[]⟩,
    ⟨5,[999],[],⟨"docs-check","missing dependency"⟩,[.line "f" ["1"] 8 (.del 7)],[]⟩,
    ⟨4,[3],[],⟨"docs-check","duplicate change"⟩,[],[]⟩]
  for o in bad do
    let cs := forkBase ++ [o] ++ [⟨6,[4],[],⟨"docs-check","after refusal"⟩,
      [.line "f" ["1"] 9 (.ins (.atom 7) .stop)],[]⟩]
    let (ob,lb) := wire cs
    errors := errors + verifyBytes ob lb
    cases := cases+2
    counts := inspectChanges cs counts
  let (ob,lb) := wire (extend [1,0,1,0])
  let corrupt := [((ob.push 255),lb), (ob,lb.push 255),
    (ob,((writeRecords Codec.bytes [.land 999]).toByteArray)),
    ((framesB [ByteArray.mk #[255,255]]),lb),
    (ob,(writeRecords Codec.bytes [.submit (objHash [255])]).toByteArray),
    (ByteArray.empty,ByteArray.empty),
    (ob.extract 0 (ob.size/2),lb), (ob,lb.extract 0 (lb.size/2))]
  for (a,b) in corrupt do
    errors := errors + verifyBytes a b
    cases := cases+2
  errors := errors + counts.certErrors
  unless counts.hits > 0 && counts.refused > 0 && counts.unrelated > 0 && counts.linear > 0 && counts.unhealthy > 0 do
    errors := errors+1
  IO.println s!"cases {cases}, counters {repr counts}, mismatches {errors}"
  return if errors == 0 then 0 else 1
