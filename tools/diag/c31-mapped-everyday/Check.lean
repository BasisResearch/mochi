import Mochi.Foot.CheckoutNumbered
import Mochi.Foot.ConflictsMemo
import Mochi.Foot.CheckoutMerge
import Mochi.Foot.EverydayPlan
import Mochi.Foot.EverydayIndexed
import Mochi.Foot.PrepareResolve
import Mochi.Foot.PlainCheckout
import Mochi.Foot.PrefixMemo
import Mochi.Foot.EverydayBasis

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot Mochi.Remote

def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h,objs) ← st.objs.putObj cobjC o
  let submitted ← ({st with objs := objs} : FState).submit o
  let landed ← submitted.land o.id
  return {landed with log := st.log ++ [.submit h,.land o.id]}

def seed : CObj := ⟨1,[],[],⟨"writes","one file"⟩,
  [.tree 1 (.mk .root "a.lean" .file),.line "f" ["1"] 2 (.ins .start .stop)],
  [(2,"theorem answer : True := by trivial\n".toUTF8)]⟩

def sameReadPlan (a b : Plan) : Bool :=
  a.batch.isNone && b.batch.isNone &&
    eqB (respForB 3 (.acts a.server)) (respForB 3 (.acts b.server)) &&
    eqB (renderB (.proto [3] false) a.reply) (renderB (.proto [3] false) b.reply)

def sameActs (a b : Option (List Action)) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => eqB (respForB 3 (.acts x)) (respForB 3 (.acts y))
  | _,_ => false

def main (_ : List String) : IO UInt32 := do
  let some first := appendLand default seed | throw (IO.userError "seed refused")
  let cases : List (String × List CObj) :=
    [("clean",[]),
     ("executable",[⟨2,[1],[],⟨"mode","make executable"⟩,[.tree 10 (.chmod 1 .root "a.lean" .exe)],[]⟩]),
     ("symlink",[⟨2,[1],[],⟨"mode","make symlink"⟩,[.tree 10 (.chmod 1 .root "a.lean" .link)],[]⟩]),
     ("mode conflict",[⟨2,[1],[],⟨"mode","left executable"⟩,[.tree 10 (.chmod 1 .root "a.lean" .exe)],[]⟩,
       ⟨3,[1],[],⟨"mode","right symlink"⟩,[.tree 11 (.chmod 1 .root "a.lean" .link)],[]⟩]),
     ("two heads",[⟨2,[1],[],⟨"left","read left"⟩,[],[]⟩,
       ⟨3,[1],[],⟨"right","read right"⟩,[],[]⟩]),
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
  for (label,cs) in cases do
    let mut st := first
    for o in cs do
      let some next := appendLand st o | throw (IO.userError s!"{label} refused {o.id}")
      st := next
    let R := Rd.ofState st
    let S : RdMachine.SnapF := ⟨Thunk.pure ByteArray.empty,ByteArray.empty,ByteArray.empty,.ok (StoreRd.ofState st)⟩
    for rows in [[],[(1,[.stale])],[(1,[.conflicted]),(999,[.stale])],
        [(1,[.stale,.conflicted]),(1,[.stale])]] do
      for json in [false,true] do
        let a := ConflictsMemo.plan R rows json
        let b := ConflictsStream.plan R rows json
        checks := checks+1
        if !sameReadPlan a b then
          mismatches := mismatches+1
          IO.eprintln s!"conflicts memo mismatch {label}/{json}"
    for cache in [({entries := {}} : KeyCache),makeKeys R.obj R.storeOrder.toList] do
      for rows in [[],[(1,[.stale])],[(1,[.conflicted]),(999,[.stale])],
          [(1,[.stale,.conflicted]),(1,[.stale])]] do
        for json in [false,true] do
          let direct := ConflictsDrops.plan cache R rows json
          checks := checks+1
          if !sameReadPlan direct (ConflictsStream.plan R rows json) then
            mismatches := mismatches+1
            IO.eprintln s!"conflicts paths mismatch {label}/{json}"
          let a := ConflictsMemo.planKeys cache R rows json
          let b := ConflictsStream.plan R rows json
          checks := checks+1
          if !sameReadPlan a b then
            mismatches := mismatches+1
            IO.eprintln s!"conflicts keys mismatch {label}/{json}"
    for rows in [[],[(1,[.stale])],[(1,[.conflicted]),(999,[.stale])],
        [(1,[.stale,.conflicted]),(1,[.stale])]] do
      for ids in [[],["L1"],["L999"],["F1"],["L1","L1"],["L1","F1","L999"]] do
        for json in [false,true] do
          let indexed := ResolveIndexed.items (makeKeys R.obj R.storeOrder.toList) ids R rows
          checks := checks+1
          if !sameReadPlan (actionsPlan (itemsActs json indexed))
              (actionsPlan (itemsActs json (ResolveStreamItems.selected ids R rows))) then
            mismatches := mismatches+1
            IO.eprintln s!"indexed selected mismatch {label}/{ids}/{json}"
          let a := actionsPlan (itemsActs json (ResolveStreamItems.selected ids R rows))
          let b := actionsPlan (itemsActs json (ResolveSelected.items ids R rows))
          checks := checks+1
          if !sameReadPlan a b then
            mismatches := mismatches+1
            IO.eprintln s!"resolve selected mismatch {label}/{ids}/{json}"
    let cache := makeKeys R.obj R.storeOrder.toList
    if st.frontier.length != 1 then
      for json in [false,true] do
        let actual := CheckoutMerge.multi cache 7 R "merge-probe" json
        let expected := Mochi.Impl.Agent.headWorkspaceOn ({now := 7} : Mochi.Impl.Agent.Input)
          json "merge-probe" [] [] st
        checks := checks+1
        if !eqB (respForB 3 (.acts actual)) (respForB 3 (.acts expected)) then
          mismatches := mismatches+1
          IO.eprintln s!"multihead mismatch {label}/{json}"
    -- Arbitrary readers retain first scan occurrence, even when IDs and keys differ.
    for keys in [#[1,2,3],#[3,2,1],#[3,3,2,1,999],#[]] do
      let Q := {R with storeOrder := keys, obj := fun k =>
        if k == 3 then some {seed with id := 55} else
        if k == 2 then some {seed with id := 55, info := ⟨"second","duplicate id"⟩} else R.obj k}
      for i in [0,1,2,3,55,999] do
        checks := checks+1
        let a := (IdLookup.lookup Q (IdLookup.make Q) i).map (fun c => (c.id,c.deps,c.reads,c.info.agent,c.info.intent,c.writes))
        let b := (ReplyRd.findScan Q (·.id == i)).map (fun c => (c.id,c.deps,c.reads,c.info.agent,c.info.intent,c.writes))
        if a != b then
          mismatches := mismatches+1
          IO.eprintln s!"ordered lookup mismatch {label}/{keys}/{i}"
    for tab in [none,some (buildFlatTab R (st.main.back?.getD 1))] do
      for rows in [[],[(1,[.stale])],[(1,[.conflicted]),(999,[.stale])],[(1,[.stale]),(1,[.stale])]] do
        for ids in [[],["L1"],["L999"],["F1"],["L1","L1"],["L1","F1","L999"]] do
          for json in [false,true] do
            for files in [([] : WorkspaceB),RefreshRd.viewFilesAnyB R (some 1),
                Mochi.Impl.Agent.mkWorkspaceB [(["a.lean"],"theorem answer : True := by trivial\n-- edit\n".toUTF8)]] do
              let inp : Mochi.Impl.Agent.Input := {now := 7,base := "1\n".toUTF8.toList}
              let a := ResolvePrepared.acts tab cache R rows inp files ids "resolve-probe" "probe" [] json
              let b := ResolveStreamItems.acts R rows inp files ids "resolve-probe" "probe" [] json
              let indexed := ResolveIndexed.acts tab cache R rows inp files ids "resolve-probe" "probe" [] json
              checks := checks+1
              if !sameActs indexed a then
                mismatches := mismatches+1
                IO.eprintln s!"resolve indexed mismatch {label}/{ids}/{json}"
              checks := checks+1
              if !sameActs a b then
                mismatches := mismatches+1
                IO.eprintln s!"resolve prepared mismatch {label}/{ids}/{json}"
      if st.frontier.length != 1 then
        for json in [false,true] do
          checks := checks+1
          let a := CheckoutMergeTab.multi tab cache 7 R "merge-probe" json
          let b := CheckoutMerge.multi cache 7 R "merge-probe" json
          if !eqB (respForB 3 (.acts a)) (respForB 3 (.acts b)) then
            mismatches := mismatches+1
            IO.eprintln s!"merge flat mismatch {label}/{json}"
    for fo in [none,some [],some [(1,["first"]),(1,["second"]),(2,[])]] do
      for key in [[],["f"],["f","1"],["f","01"],["f","2"],["f","999"],["f","bad"],["g","1"],["f","1","extra"]] do
        let src := ReplyRd.src R []
        let a := ConflictReadPaths.lookup (ConflictReadPaths.make fo) key
        let b := if Mochi.Impl.Agent.liveKeyQ fo key then Mochi.Impl.Agent.keyPathQ src fo key else none
        checks := checks+1
        if a != b then
          mismatches := mismatches+1
          IO.eprintln s!"indexed live path mismatch {label}/{key}"
    for cache in [({entries := {}} : KeyCache),makeKeys R.obj R.storeOrder.toList] do
      for targets in [[],[1],[1,1,2,999]] do
        checks := checks+1
        if DropMeta.onTargets cache R targets != LandDrops.onTargets R targets then
          mismatches := mismatches+1
          IO.eprintln s!"compact drop metadata mismatch {label}/{targets}"
      for tab in [none,some (buildFlatTab R (st.main.back?.getD 1))] do
        for i in st.main.toList ++ [0,999] do
          for files in [([] : WorkspaceB),RefreshRd.viewFilesAnyB R (some i)] do
            checks := checks+1
            if StrictRetryTab.find tab cache R "writes" "one file" (.change 1) files !=
                RetryRd.findKeys cache R "writes" "one file" (.change 1) files then
              mismatches := mismatches+1
              IO.eprintln s!"strict flat retry mismatch {label}/{i}"
    for ids in [[],["L1"],["L999"],["F1"],["L1","L1","F1"]] do
      let inp : Mochi.Impl.Agent.Input := {reads := "a.lean\n".toUTF8.toList}
      let cmd := Mochi.Impl.Agent.ACmd.resolve ids "resolve-probe" "probe" [] true
      let a := PrepareResolve.command R inp cmd
      let b := Mochi.Foot.withFlagReadsRd R inp cmd
      checks := checks+1
      let same := match a,b with
        | .resolve xs w it rs j,.resolve ys v jt ts k => xs == ys && w == v && it == jt && rs == ts && j == k
        | _,_ => false
      if !same then
        mismatches := mismatches+1
        IO.eprintln s!"compact request mismatch {label}/{ids}"
    for tab in [none,some (buildFlatTab R (st.main.back?.getD 1))] do
      for cache in [({entries := {}} : KeyCache),makeKeys R.obj R.storeOrder.toList] do
        for json in [false,true] do
          let olds := none :: (st.main.toList.map fun c => some (c,FlatBootReuse.canonical R c))
          for old in olds do
            for cmd in [Mochi.Impl.Agent.ACmd.wsNew "compact-probe" none json,Mochi.Impl.Agent.ACmd.wsView "compact-probe" json] do
              for version in [3,4] do
                let req := (ReqB.agent cmd ({} : InputB)).toReq
                let a := PlainCheckout.ws old tab cache 7 (.proto [version] false) req R
                let b := Direct.wsNewSaved old tab cache 7 (.proto [version] false) req R
                checks := checks+1
                let same := match a,b with
                  | none,none => true
                  | some (sa,ba),some (sb,bb) => eqB ba bb && eqB (respForB version (.acts sa)) (respForB version (.acts sb))
                  | _,_ => false
                if !same then
                  mismatches := mismatches+1
                  IO.eprintln s!"workspace envelope mismatch {label}/{json}/{version}"
            checks := checks+1
            if PrefixMemo.advance cache R old != FlatBootReuse.advance cache R old ||
                !eqB (PrefixMemo.produce cache R old ()) (FlatPacketRefs.produce cache R old ()) then
              mismatches := mismatches+1
              IO.eprintln s!"prefix producer mismatch {label}"
    -- Dense schedule guards preserve the original fold for reordered, duplicate,
    -- missing and out-of-range IDs as well as the ordinary historical prefix.
    for main in [st.main,st.main.reverse,#[1,1,2,999],#[65536,1],#[]] do
      let Q := {R with main := main}
      for cache in [({entries := {}} : KeyCache),makeKeys Q.obj Q.storeOrder.toList] do
        for i in [0,1,2,999,65536] do
          let schedule := SnapshotDense.schedule cache Q i
          for p in [["f","1"],["f","999"],["missing"]] do
            let actual := (SnapshotDense.run cache Q i schedule p).value
            let expected := ((SnapshotJoinMemo.tableAt cache Q p i).getD i SnapshotJoinMemo.empty).value
            checks := checks+1
            if actual.opsRev != expected.opsRev || actual.edgesRev != expected.edgesRev ||
                readLines Q (.lines actual) != readLines Q (.lines expected) then
              mismatches := mismatches+1
              IO.eprintln s!"dense snapshot mismatch {label}/{main}/{i}/{p}"
    let olds := none :: (st.main.toList.map fun c => some (c,FlatBootReuse.canonical R c))
    for tab in [none,some (buildFlatTab R (st.main.back?.getD 1))] do
      for cache in [({entries := {}} : KeyCache),makeKeys R.obj R.storeOrder.toList] do
        for i in st.main.toList ++ [0,999] do
          for boot in [none,some 1,some i] do
            for base in [([] : WorkspaceB),RefreshRd.viewFilesAnyB R (some i)] do
              for old in [none,some (i,[]),some (i,[(1,["bad"],none)])] do
                let fresh := EverydayBasis.produce base old tab boot cache R i ()
                let original := BasisPacket.produceRefs base old tab (BasisPacket.basisReaderAt boot cache R i) i ()
                checks := checks+1
                if !eqB fresh original then
                  mismatches := mismatches+1
                  IO.eprintln s!"historical basis packet mismatch {label}/{i}"
    for tab in [none,some (buildFlatTab R 1),some (buildFlatTab R (st.main.back?.getD 1))] do
      for cache in [({entries := {}} : KeyCache),makeKeys R.obj R.storeOrder.toList] do
        for i in st.main.toList ++ [0,999] do
          for name in ["probe","../escape","bad/name",".mochi"] do
            for inp in [({} : InputB),{base := "1".toUTF8},
                {files := [(["already"],"kept bytes".toUTF8)]}] do
              for json in [false,true] do
                let req := ReqB.agent (.wsNew name (some i) json) inp
                let expected := RdMachine.planWsKey true (some []) 7 R req S
                let actual := CheckoutNumbered.nativePlan tab cache true (some []) 7 req S
                checks := checks+1
                if !sameReadPlan actual expected then
                  mismatches := mismatches+1
                  IO.eprintln s!"numbered native mismatch {label}/{i}/{name}/{json}"
                for old in olds do
                  let a := CheckoutNumbered.numbered old tab cache 7 R name i json inp
                  checks := checks+1
                  if !sameReadPlan a expected then
                    mismatches := mismatches+1
                    IO.eprintln s!"numbered saved mismatch {label}/{i}/{name}/{json}"
  IO.println s!"everyday readers checks {checks}, mismatches {mismatches}; known/missing/invalid/existing/history/empty/conflicted covered"
  return if mismatches == 0 then 0 else 1
