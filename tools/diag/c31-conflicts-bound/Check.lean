import Mochi.Foot.ConflictsBound
import Mochi.Hot.BootFlatLinks
open Mochi Mochi.Lines Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def wire (changes : List CObj) (records : Option (List (Record Hash)) := none) : ByteArray × ByteArray :=
  let encoded := changes.map fun o => cobjC.enc o
  let rs := records.getD ((changes.zip encoded).flatMap fun (o,bs) => [.submit (objHash bs),.land o.id])
  (framesB (encoded.map List.toByteArray), (writeRecords Codec.bytes rs).toByteArray)

def first : CObj := ⟨1,[],[],⟨"docs-check","base"⟩,
  [.tree 1 (.mk .root "f" .file), .line "f" ["1"] 2 (.ins .start .stop),
   .tree 3 (.mk .root "g" .file), .line "f" ["3"] 4 (.ins .start .stop)],[(2,"x\n\"\\λ".toUTF8),(4,⟨#[0,255,10,34]⟩)]⟩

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


def encoded (p : Mochi.Remote.Plan) (j : Bool) : Bytes :=
  Mochi.Remote.encodeResp (.acts (p.localActs (.conflicts j)))

def signature (c : Change R) :=
  (c.id,c.deps,c.reads,c.info.agent,c.info.intent,c.writes)

def verify (cs : List CObj) : Nat × Bool := Id.run do
  let (ob,lb) := wire cs
  match loadRowsLinksB false ob lb with
  | .error _ => return (0,false)
  | .ok (st,expected) =>
    let R := Rd.ofState st
    let cache := makeKeys R.obj R.storeOrder.toList
    let actual := ConflictsCold.cold cache R
    let mut errors := 0
    if actual != ColdRows.cold ⟨{}⟩ R then errors := errors+1
    if R.nextId != ConflictsRd.inodeBound (ReplyRd.store R) then errors := errors+1
    if ConflictsMeta.written R (fun _ => true) != ReplyRd.written R (fun _ => true) then errors := errors+1
    for i in st.storeOrder.toList ++ [0,999] do
      if (ConflictsMeta.lookup R i).map signature != (ReplyRd.findScan R (·.id == i)).map signature then errors := errors+1
    for rs in [[],expected,[(999,[.stale]),(1,[.conflicted])]] do
      for j in [false,true] do
        if encoded (ConflictsBound.planKeys cache R rs j) j != encoded (ConflictsRd.plan R rs j) j then
          errors := errors+1
    if let some rs := actual then
      if rs != expected then errors := errors+1
      for j in [false,true] do
        if encoded (ConflictsBound.planKeys cache R rs j) j !=
            encoded (ConflictsRd.plan R expected j) j then errors := errors+1
    return (errors,actual.isSome)

def treeCases : List (List CObj) := [
  [first,⟨2,[1],[],⟨"check","remove"⟩,[.tree 8 (.rm 1)],[]⟩,
    ⟨3,[1],[],⟨"check","unseen"⟩,[.line "f" ["1"] 9 (.ins (.atom 2) .stop)],[]⟩],
  [first,⟨2,[1],[],⟨"check","rename a"⟩,[.tree 8 (.mv 1 .root "a")],[]⟩,
    ⟨3,[1],[],⟨"check","rename b"⟩,[.tree 9 (.mv 1 .root "b")],[]⟩],
  [⟨1,[],[],⟨"check","cycle"⟩,[.tree 1 (.mk .root "a" .dir),
    .tree 2 (.mk (.inode 1) "b" .dir),.tree 3 (.mv 1 (.inode 2) "a")],[]⟩],
  [first,⟨2,[1],[],⟨"check","remove"⟩,[.tree 8 (.rm 1)],[]⟩,
    ⟨3,[1],[],⟨"check","unseen"⟩,[.line "f" ["1"] 9 (.ins (.atom 2) .stop)],[]⟩,
    ⟨4,[2,3],[],⟨"check","resolve F1"⟩,[],[]⟩],
  [first,⟨2,[1],[],⟨"check","missing parent"⟩,[.tree 8 (.mv 1 (.inode 99) "f")],[]⟩]]

def main : IO UInt32 := do
  let mut errors := 0
  let mut count := 0
  let mut accepted := 0
  for cs in (schedules 3).map extend ++
      (List.range (forkBase.length+1)).map (forkBase.take ·) ++ treeCases do
    let (e,a) := verify cs
    errors := errors+e
    accepted := accepted+(if a then 1 else 0)
    count := count+1
  IO.println s!"cases {count}, accepted {accepted}, refused {count-accepted}, mismatches {errors}"
  return if errors == 0 && accepted > 0 && accepted < count then 0 else 1
