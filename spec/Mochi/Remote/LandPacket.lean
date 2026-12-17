import Mochi.Remote.ReplanPreparedU
import Mochi.Hot.ReplyStoreScan
import Mochi.Hot.SnapshotStoredB
import Mochi.Remote.PackedPlan

/-! Keep a successful snapshot as its already serialized body. The original
framed-action conversion is retained for every exceptional/callback case. -/
set_option maxHeartbeats 2000000

namespace Mochi.Remote.LandPacket
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign SnapshotPayloadDeferred

/-- Non-append messages, independent of the large snapshot body. -/
def messages (json : Bool) (p : Packet) (rest : List Action) : List Action :=
  (if json then [] else [say p.message]) ++
    rest.filter (fun a => match a with | .append .. => false | _ => true)

def pack (json : Bool) (p : Packet) (rest : List Action) : Plan :=
  match BatchShared.parse (p.records ++ appendedTo logFile rest) with
  | some records =>
    let msgs := messages json p rest
    ⟨some ⟨[p.body.toList],records⟩,msgs.filter serverSide,.acts (msgs.filter clientSide)⟩
  | none => ReplanMemo.actsPlan [Action.err "internal error: an append is not whole frames\n"]

theorem parse_frame (body : Bytes) : BatchShared.parse (frame body) = some [body] := by
  rw [BatchShared.parse_eq]
  have hf : frame body = frames [body] := by simp [frames]
  rw [hf]
  have hv : Crash.valid (frames [body]) = frames [body] := by
    change frames (readLog (frames [body])) = _
    rw [readLog_frames]
  simp only [hv,↓reduceIte,readLog_frames]

theorem pack_eq (json : Bool) (p : Packet) (rest : List Action)
    (ho : appendedTo objFile rest = []) :
    pack json p rest = ReplanMemo.actsPlan (noOut json p.actions ++ rest) := by
  have hcollect (f : String) (as : List Action) : BatchShared.collect f as = appendedTo f as := by
    rw [BatchShared.collect_eq]; rfl
  have hm : (noOut json p.actions ++ rest).filter
      (fun a => match a with | .append .. => false | _ => true) = messages json p rest := by
    cases json <;> simp [noOut,Packet.actions,messages,say]
  have hx : BatchShared.collect objFile (noOut json p.actions ++ rest) = frame p.body.toList := by
    rw [hcollect,ResolvePost.appended_append,ResolvePost.appended_noOut,ho]
    simp [Packet.actions,appendedTo,objFile,logFile,say]
  have hy : BatchShared.collect logFile (noOut json p.actions ++ rest) = p.records ++ appendedTo logFile rest := by
    rw [hcollect,ResolvePost.appended_append,ResolvePost.appended_noOut]
    simp [Packet.actions,appendedTo,objFile,logFile,say]
  rw [←BatchShared.actsPlan_eq]
  simp only [BatchShared.actsPlan,BatchShared.batchOf,hx,hy,hm,frame_nonempty,
    Bool.false_eq_true,false_and,↓reduceIte,parse_frame]
  cases he : BatchShared.parse (p.records ++ appendedTo logFile rest) <;> cases json <;>
    simp [pack,he,ReplanMemo.actsPlan,Crash.batchOf,serverSide,clientSide,messages,noOut,Packet.actions,say] <;> exact ⟨rfl,rfl⟩

def packStored (json : Bool) (p : Packet) (rest : List Action) : PackedPlan.Packed :=
  match BatchShared.parse (p.records ++ appendedTo logFile rest) with
  | some records =>
    let msgs := messages json p rest
    ⟨some p.body,⟨some ⟨[],records⟩,msgs.filter serverSide,.acts (msgs.filter clientSide)⟩⟩
  | none => PackedPlan.plain (ReplanMemo.actsPlan [Action.err "internal error: an append is not whole frames\n"])

theorem packStored_eq (json : Bool) (p : Packet) (rest : List Action) :
    PackedPlan.expand (packStored json p rest) = pack json p rest := by
  unfold packStored pack
  cases BatchShared.parse (p.records ++ appendedTo logFile rest) <;> rfl

/-- Optional post-state, accompanied below by equality to replay of the batch. -/
structure Result where
  plan : Thunk Plan
  packed : Thunk PackedPlan.Packed
  packed_ok : PackedPlan.expand packed.get = plan.get
  memo : Memo
  post : Option FState

@[inline] def Result.value (r : Result) : Plan × Memo := (r.plan.get,r.memo)

def plain (r : Plan × Memo) : Result :=
  ⟨Thunk.pure r.1,Thunk.pure (PackedPlan.plain r.1),rfl,r.2,none⟩

def checked (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) : Result :=
  let fallback := Thunk.mk fun _ => plain (ReplanDelta.fromActs
    (LandPayloadDeferred.checked prep m tab inp files json ws o l st dir ag it rd b on cid extra))
  let pr := p4OnB st files on
  let stored := SnapshotStoredB.landResult m tab st pr.1 ag it rd on cid
  match stored.1 with
  | .error _ => fallback.get
  | .ok (st2,p,tail) =>
    if !LandCheckedShared.appendEmpty objFile tail then fallback.get else
    let r := ReplyStoreScan.reply stored.2 inp json ws dir cid
      extra pr.2 false (Agent.ResolveThin.report st2 cid)
    if LandCheckedShared.appendEmpty objFile r.1 && LandCheckedShared.appendEmpty logFile r.1 then
      -- a mode change to land (C27-R-modes-land) goes the unpacked way, which lands it
      if (modeStep st (noOut json p.actions ++ (noOut json tail ++ r.1)) inp ag it).isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then
        ⟨Thunk.mk (fun _ => pack json p (noOut json tail ++ r.1)),
          Thunk.mk (fun _ => packStored json p (noOut json tail ++ r.1)),
          packStored_eq json p _,r.2,if (BatchShared.parse (p.records ++ appendedTo logFile tail)).isSome then some st2 else none⟩
      else plain (ReplanDelta.fromActs
        (failA json "internal error: a retry would not recognise this landing; nothing was changed",r.2)))
      else fallback.get
    else fallback.get

theorem noOut_append (json : Bool) (a b : List Action) :
    noOut json (a ++ b) = noOut json a ++ noOut json b := by
  cases json <;> simp [noOut]

theorem checked_eq (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    (checked prep m tab inp files json ws o l st dir ag it rd b on cid extra).value =
      ReplanDelta.fromActs (ReplanPrepared.landChecked prep m tab inp files json ws o l st dir ag it rd b on cid extra) := by
  rw [←LandCheckedShared.checked_eq,←LandPayloadDeferred.checked_eq]
  unfold checked
  simp only [ReplyStoreScan.reply_eq,SnapshotStoredB.landResult_eq]
  try dsimp only
  cases hs : (SnapshotPayloadDeferred.landResult m tab st (p4OnB st files on).1 ag it rd on cid).1 with
  | error e => rfl
  | ok ready =>
    obtain ⟨st2,p,tail⟩ := ready
    dsimp only
    by_cases ht : LandCheckedShared.appendEmpty objFile tail = true
    · simp only [ht,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      unfold LandPayloadDeferred.checked
      simp only [hs]
      split
      · next he =>
        have ho := he
        simp only [Bool.and_eq_true,LandCheckedShared.appendEmpty_eq,List.isEmpty_iff] at ho
        have ht' : appendedTo objFile tail = [] := by
          simpa only [LandCheckedShared.appendEmpty_eq,List.isEmpty_iff] using ht
        have hx : appendedTo objFile (noOut json tail ++ (ReplyShapePlan.reply (SnapshotPayloadDeferred.landResult m tab st (p4OnB st files on).1 ag it rd on cid).2 inp json ws dir cid extra (p4OnB st files on).2 false (Agent.ResolveThin.report st2 cid)).1) = [] := by
          rw [ResolvePost.appended_append,ResolvePost.appended_noOut,ht',ho.1];rfl
        split
        · next hmode =>
          split <;>
            first
              | (simp only [hmode,↓reduceIte,ReplanDelta.fromActs,plain,Result.value,Thunk.get,
                  pack_eq json p _ hx,noOut_append,List.append_assoc]; done)
              | (simp only [hmode,↓reduceIte,ReplanDelta.fromActs,plain,Result.value,Thunk.get,
                  noOut_append,List.append_assoc]
                 rfl)
        · next hmode =>
          simp only [Bool.not_eq_true] at hmode
          simp only [hmode,Bool.false_eq_true,↓reduceIte,ReplanDelta.fromActs,plain,Result.value,
            Thunk.get,noOut_append,List.append_assoc]
          rfl
      · rfl
    · have hn : LandCheckedShared.appendEmpty objFile tail = false := Bool.eq_false_iff.2 ht
      simp only [hn,Bool.not_false,↓reduceIte,Thunk.get,plain,Result.value]
      rfl


theorem parse_some {bytes : Bytes} {parts : List Bytes}
    (h : BatchShared.parse bytes = some parts) : frames parts = bytes := by
  rw [BatchShared.parse_eq] at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem packet_after {m : Memo} {tab : Option TabI} {st st2 : FState}
    {files : WorkspaceB} {ag it : String} {rd : List (List String)} {on : Option ChangeId}
    {cid : ChangeId} {p : Packet} {records : List Bytes} {tail : List Action}
    (hs : (SnapshotPayloadDeferred.landResult m tab st files ag it rd on cid).1 = .ok (st2,p,tail))
    (ho : appendedTo objFile tail = [])
    (hp : BatchShared.parse (p.records ++ appendedTo logFile tail) = some records) :
    st.extend [p.body.toList] records = .ok st2 := by
  have hr : (SnapshotPostShared.landResult m tab st files ag it rd on cid).1 = (p.actions ++ tail,some st2) := by
    rw [←SnapshotPayloadDeferred.landResult_eq]
    simp only [hs,SnapshotPayloadDeferred.render]
  have ha := ResolvePost.extend_after (SnapshotPostShared.landResult_after hr)
  have hx : appendedTo objFile (p.actions ++ tail) = frame p.body.toList := by
    rw [ResolvePost.appended_append,ho]
    simp [Packet.actions,appendedTo,objFile,logFile,say]
  have hy : appendedTo logFile (p.actions ++ tail) = p.records ++ appendedTo logFile tail := by
    rw [ResolvePost.appended_append]
    simp [Packet.actions,appendedTo,objFile,logFile,say]
  rw [hx,hy,←ResolvePost.frames_one,readLog_frames,←parse_some hp,readLog_frames] at ha
  exact ha

def Certified (st : FState) (r : Result) : Prop :=
  ∀ s, r.post = some s → ∃ b, r.value.1.batch = some b ∧ st.extend b.objs b.recs = .ok s

theorem plain_certified (st : FState) (r : Plan × Memo) : Certified st (plain r) := by
  intro s h
  cases h

theorem checked_certified (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    Certified st (checked prep m tab inp files json ws o l st dir ag it rd b on cid extra) := by
  unfold checked
  simp only [SnapshotStoredB.landResult_eq]
  try dsimp only
  cases hs : (SnapshotPayloadDeferred.landResult m tab st (p4OnB st files on).1 ag it rd on cid).1 with
  | error e => exact plain_certified st _
  | ok ready =>
    obtain ⟨st2,p,tail⟩ := ready
    dsimp only
    by_cases ht : LandCheckedShared.appendEmpty objFile tail = true
    · simp only [ht,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have ht' : appendedTo objFile tail = [] := by
        simpa only [LandCheckedShared.appendEmpty_eq,List.isEmpty_iff] using ht
      split
      · next he =>
        have he' := he
        simp only [Bool.and_eq_true,LandCheckedShared.appendEmpty_eq,List.isEmpty_iff] at he'
        have hx : appendedTo logFile (noOut json tail ++ (ReplyStoreScan.reply (SnapshotPayloadDeferred.landResult m tab st (p4OnB st files on).1 ag it rd on cid).2 inp json ws dir cid extra (p4OnB st files on).2 false (Agent.ResolveThin.report st2 cid)).1) = appendedTo logFile tail := by
          rw [ResolvePost.appended_append,ResolvePost.appended_noOut,he'.2,List.append_nil]
        split <;>
          first
            | exact plain_certified st _
            | (cases hp : BatchShared.parse (p.records ++ appendedTo logFile tail) with
               | none => intro s h; cases h
               | some records =>
                 intro s h
                 cases h
                 exact ⟨⟨[p.body.toList],records⟩,by simp only [Result.value,Thunk.get,pack,hx,hp],
                   packet_after hs ht' hp⟩)
            | (split <;>
                first
                  | exact plain_certified st _
                  | (cases hp : BatchShared.parse (p.records ++ appendedTo logFile tail) with
                     | none => intro s h; cases h
                     | some records =>
                       intro s h
                       cases h
                       exact ⟨⟨[p.body.toList],records⟩,by simp only [Result.value,Thunk.get,pack,hx,hp],
                         packet_after hs ht' hp⟩))
      · exact plain_certified st _
    · have hn : LandCheckedShared.appendEmpty objFile tail = false := Bool.eq_false_iff.2 ht
      simp only [hn,Bool.not_false,↓reduceIte]
      exact plain_certified st _


def run (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) : Result :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then plain (ReplanDelta.fromActs (failA json "a workspace cannot be inside .mochi", m)) else
  match Base.parse inp.base with
  | none => plain (ReplanDelta.fromActs (failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)", m))
  | some b =>
    match priorLandingWBU st (preSt st) (ag.getD (wsId ws)) it b files with
    | some c => plain (ReplanDelta.fromActs (retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk), m))
    | none =>
    if !(baseOn st b).2 then
      plain (ReplanDelta.fromActs (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m))
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := prep.fieldStatus st (baseOn st b).1 files
      let pr := prep.p4 st files (baseOn st b).1
      let la := leftAloneIf st (mkWorkspaceB pr.1) (baseOn st b).1
        (prep.undecided st (baseOn st b).1 [])
      let us := undecidedOf la (prep.undecided st (baseOn st b).1 [])
      if !us.isEmpty then plain (ReplanDelta.fromActs (failA json (undecidedMsg us), m)) else
      if la.isEmpty then
        checked prep m tab inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
          b (baseOn st b).1 st.nextChange (ReplanDelta.landExtra inp files json gr fs)
      else
        plain (ReplanDelta.fromActs (landCheckedOnHKGU (sidePatch st la) tab inp files json (wsId ws) o l st pr dir
          (ag.getD (wsId ws)) it (rd ++ gr) b (baseOn st b).1 st.nextChange
          (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk))), m))

theorem run_eq (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) :
    (run prep m tab inp files ws ag it rd json o l st).value =
      ReplanDelta.fromActs (ReplanPrepared.runLandU prep m tab inp files ws ag it rd json o l st) := by
  unfold run ReplanPrepared.runLandU
  repeat first | rfl | apply checked_eq | dsimp only | (split <;> try simp_all only)

theorem run_certified (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) :
    Certified st (run prep m tab inp files ws ag it rd json o l st) := by
  unfold run
  repeat first | apply plain_certified | apply checked_certified | dsimp only | (split <;> try simp_all only)


def base (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Result :=
  match S.st with
  | .ok st =>
    if prov && hotGate st then run prep m tab {i.meta with now} i.files ws ag it rd j
      ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else plain (planLandGTU tab prov ws ag it rd j {i.meta with now} i.files S,m)
  | .error _ => plain (planLandGTU tab prov ws ag it rd j {i.meta with now} i.files S,m)

theorem base_eq (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (base prep m tab prov now ws ag it rd j i S).value = ReplanPrepared.baseLandU prep m tab prov now ws ag it rd j i S := by
  unfold base ReplanPrepared.baseLandU
  cases S.st <;> dsimp only <;> (try rfl)
  split
  · exact run_eq ..
  · rfl

theorem base_certified (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT)
    (st : FState) (hs : S.st = .ok st) :
    Certified st (base prep m tab prov now ws ag it rd j i S) := by
  unfold base
  rw [hs]
  dsimp only
  split
  · apply run_certified
  · apply plain_certified

def land (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Result :=
  match S.st with
  | .error _ => base prep m tab prov now ws ag it rd j i S
  | .ok st =>
    match retryLandKPB (prov && hotGate st) kept ws ag it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => plain (ReplanMemo.actsPlan acts,m)
    | none => base prep m tab prov now ws ag it rd j i S

theorem land_eq (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (land prep m tab prov kept now ws ag it rd j i S).value = ReplanPrepared.landU prep m tab prov kept now ws ag it rd j i S := by
  unfold land ReplanPrepared.landU
  repeat first | rfl | apply base_eq | dsimp only | (split <;> try simp_all only)

theorem land_certified (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) (st : FState) (hs : S.st = .ok st) :
    Certified st (land prep m tab prov kept now ws ag it rd j i S) := by
  unfold land
  rw [hs]
  dsimp only
  split
  · apply plain_certified
  · exact base_certified _ _ _ _ _ _ _ _ _ _ _ _ st hs

def mk (prep : ReplanPrepared.Readers) (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Result :=
  match req with
  | .agent (.land ws ag it rd j) i => land prep m tab prov kept now ws ag it rd j i S
  | _ => plain (ReplanPrepared.mkU prep m prov rows kept tab now req S)

theorem mk_eq (prep : ReplanPrepared.Readers) (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (mk prep m prov rows kept tab now req S).value = ReplanPrepared.mkU prep m prov rows kept tab now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp => cases cmd <;> first | exact land_eq .. | rfl

theorem mk_certified (prep : ReplanPrepared.Readers) (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) (st : FState) (hs : S.st = .ok st) :
    Certified st (mk prep m prov rows kept tab now req S) := by
  cases req with
  | other r => exact plain_certified st _
  | agent cmd inp => cases cmd <;> first | exact land_certified _ _ _ _ _ _ _ _ _ _ _ _ _ st hs | exact plain_certified st _


def baseValue (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Plan × Memo :=
  (base prep m tab prov now ws ag it rd j i S).value

theorem base_compiler : @ReplanPrepared.baseLandU = @baseValue := by
  funext prep m tab prov now ws ag it rd j i S
  exact (base_eq prep m tab prov now ws ag it rd j i S).symm

#print axioms pack_eq
#print axioms checked_eq
#print axioms run_eq
#print axioms base_eq
#print axioms base_compiler
end Mochi.Remote.LandPacket
