import Mochi.Foot.CheckoutSaved
import Mochi.Foot.P4BytesRead
import Mochi.Foot.P4TabRead
import Mochi.Foot.WriteReadCache
import Mochi.Foot.SnapshotArrays
import Mochi.Foot.ReplyTabView
import Mochi.Foot.LandTreeMemo
import Mochi.Foot.LandTextCache

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot Mochi.Remote

def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h,objs) ← st.objs.putObj cobjC o
  let submitted ← ({st with objs := objs} : FState).submit o
  let landed ← submitted.land o.id
  return {landed with log := st.log ++ [.submit h,.land o.id]}

def seed : CObj := ⟨1,[],[],⟨"writes","one file"⟩,
  [.tree 1 (.mk .root "a.lean" .file),.line "f" ["1"] 2 (.ins .start .stop)],
  [(2,"theorem answer : True := by trivial\n".toUTF8)]⟩

/-- Spell out the old dispatch so the new compiler equality cannot turn
both sides of the native comparison into the candidate. -/
def oldP4 (R : Rd) (files : WorkspaceB) (base : Option ChangeId) :=
  match base with
  | some i => if R.main.contains i then p4RebaseRd R (R.snap i) R.head files else (files, [])
  | none => (files, [])

theorem oldP4_eq (R : Rd) (files : WorkspaceB) (base : Option ChangeId) :
    oldP4 R files base = p4OnRd R files base := rfl

def itemsBytes (xs : List WsNewB.Item) : ByteArray :=
  xs.foldl (fun b x => x.encB b) ByteArray.empty

def main (_ : List String) : IO UInt32 := do
  let some first := appendLand default seed | throw (IO.userError "seed refused")
  let cases : List (String × List CObj) :=
    [("clean",[]),
     ("changed declaration",[⟨2,[1],[],⟨"writes","replace declaration"⟩,
        [.line "f" ["1"] 100 (.del 2),.line "f" ["1"] 101 (.ins .start .stop)],
        [(101,"theorem answer : True := by exact True.intro\n".toUTF8)]⟩]),
     ("negative file",[⟨2,[1],[],⟨"writes","disconnected line"⟩,
        [.line "f" ["1"] 100 (.ins .start .stop)],[(100,"new".toUTF8)]⟩]),
     ("empty tree",[⟨2,[1],[],⟨"writes","remove file"⟩,[.tree 10 (.rm 1)],[]⟩]),
     ("conflicted tree",[
       ⟨2,[1],[],⟨"left","move"⟩,[.tree 10 (.mv 1 .root "left")],[]⟩,
       ⟨3,[1],[],⟨"right","move"⟩,[.tree 11 (.mv 1 .root "right")],[]⟩,
       ⟨4,[2,3],[],⟨"merge","keep both moves"⟩,[],[]⟩])]
  let mut checks := 0
  let mut mismatches := 0
  let mut negative := false
  let mut empty := false
  let mut conflicted := false
  let mut changed := false
  for (label,cs) in cases do
    let mut st := first
    for o in cs do
      let some next := appendLand st o | throw (IO.userError s!"{label} refused {o.id}")
      st := next
    let R := Rd.ofState st
    for tab in [none,some (buildFlatTab R 1),some (buildFlatTab R (st.main.back?.getD 1))] do
      for bound in [0,1,R.nextId] do
        let S := {R with nextId := bound}
        let got := LandTextCache.reader tab S
        for x in [0,1,2,10,100,101,999] do
          checks := checks+1
          if got.text x != S.text x then mismatches := mismatches+1
    let full := LandTextCache.add (fun _ => some "x".toUTF8) (#[none],64*1024*1024) 0
    checks := checks+1
    if full.1[0]?.getD none != none then mismatches := mismatches+1
    for cache in [({entries := {}} : KeyCache),makeKeys R.obj R.storeOrder.toList] do
      let Q := snapshotTreeReader cache R
      let memo := LandTreeMemo.ops Q
      for c in st.main.toList ++ [0,999] do
        checks := checks+1
        if !(decide (LandTreeMemo.lookup Q memo c = topsOf Q c)) then mismatches := mismatches+1
      let got := LandTreeMemo.reader cache R
      for c in none :: (st.main.toList ++ [0,999]).map some do
        let a := baseGetRd got c treePath
        let b := baseGetRd R c treePath
        checks := checks+1
        if !(decide (a.treeOps = b.treeOps)) then mismatches := mismatches+1
        checks := checks+1
        if !(a.ids == b.ids) then mismatches := mismatches+1
        checks := checks+1
        if fileLinesARd got (baseGetRd got c (fileKey 1)) != fileLinesARd R (baseGetRd R c (fileKey 1)) then
          mismatches := mismatches+1
    let options := none :: (st.main.toList.map fun c => some (c,FlatBootReuse.canonical R c))
    for n in st.main.toList ++ [999] do
      for tab in [none,some (buildFlatTab R n),some (buildFlatTab R 1)] do
        for old in options do
          for json in [false,true] do
            let got := Direct.checkoutItemsSaved old tab 7 json "probe" R n "ws/probe" (.change n)
            let expected := Direct.checkoutItemsTab tab 7 json "probe" R n "ws/probe" (.change n)
            checks := checks+1
            if !eqB (itemsBytes got) (itemsBytes expected) then mismatches := mismatches+1
            if let some (c,rows) := old then
              if c == n then
                negative := negative || (!rows.isEmpty && rows.any (·.2.2.isNone))
                empty := empty || (rows.isEmpty && (TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩) == some [])
                conflicted := conflicted || (rows.isEmpty && (TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩).isNone)
      for W in [[], [(["a.lean"],"theorem answer : True := by trivial\n".toUTF8)],
          [(["a.lean"],"theorem answer : True := by decide\n".toUTF8)], [(["binary"],ByteArray.mk #[0,255,10])]] do
        for on in [none,some n] do
          let got := P4BytesRead.on R W on
          let expected := oldP4 R W on
          checks := checks+1
          if got != expected then mismatches := mismatches+1
          changed := changed || (got.1 != W || !got.2.isEmpty)
          for tab in [none,some (buildFlatTab R n),some (buildFlatTab R 1)] do
            checks := checks+1
            if P4TabRead.on tab R W on != expected then mismatches := mismatches+1
            let a := SnapshotArrays.snapshot tab R {} (Agent.mkWorkspaceB W) on "writes" "array probe" []
            let b := PatchFlatLand.snapshot tab R {} (Agent.mkWorkspaceB W) on "writes" "array probe" []
            checks := checks+1
            if cobjC.enc a != cobjC.enc b then mismatches := mismatches+1
            let v := ReplyTabView.view tab R on
            let ref := ReplyRd.view R on
            for f in [1,999] do
              checks := checks+1
              if v.lines f != ref.lines f then mismatches := mismatches+1
            for path in [["a.lean"],["missing"],[]] do
              checks := checks+1
              if (WriteReadCache.cache tab R on).lookup path !=
                  (readCache R (baseGetRd R on)).lookup path then mismatches := mismatches+1
              checks := checks+1
              if (Agent.PathCache.lookup (WriteReadCache.cacheA tab R on) path).map (List.map ByteArray.toList) !=
                  (readCache R (baseGetRd R on)).lookup path then mismatches := mismatches+1
  unless negative && empty && conflicted && changed do
    throw (IO.userError s!"coverage missing negative={negative} empty={empty} conflicted={conflicted} changed={changed}")
  IO.println s!"write readers cases {checks}, mismatches {mismatches}; negative/empty/conflicted/changed/miss/stale covered"
  return if mismatches == 0 then 0 else 1
