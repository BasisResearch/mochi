import Mochi.Foot.ResolveAdmission
import Mochi.Foot.ConflictsStream
import Mochi.Foot.ColdRows
import Mochi.Foot.ForgeAllRead
import Mochi.Foot.OwnerSlim
import Mochi.Foot.RawStream

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planBoundedReads (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req,rows with
  | .ok D,.agent (.conflicts j) _,some rs =>
    if prov && readGate D.reads then actionsPlan (itemsActs j (ConflictsStream.items D.reads rs))
    else planResolveSharedAdmission tab cache prov rows now req S
  | .ok D,.agent (.conflicts j) _,none =>
    if prov && readGate D.reads then
      match ColdRows.cold cache D.reads with
      | some rs => actionsPlan (itemsActs j (ConflictsStream.items D.reads rs))
      | none => planResolveSharedAdmission tab cache prov rows now req S
    else planResolveSharedAdmission tab cache prov rows now req S
  | _,_,_ => planResolveSharedAdmission tab cache prov rows now req S

theorem planBoundedReads_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planBoundedReads tab cache prov rows now req S =
      planResolveSharedAdmission tab cache prov rows now req S := by
  cases hd : S.rd with
  | error e => cases req <;> cases rows <;> simp only [planBoundedReads,hd]
  | ok D =>
    cases req with
    | other r => cases rows <;> simp only [planBoundedReads,hd]
    | agent cmd inp =>
      cases cmd <;> try (solve | cases rows <;> simp only [planBoundedReads,hd])
      case conflicts j =>
        cases rows with
        | none =>
          simp only [planBoundedReads,hd]
          split
          · next hg =>
            cases hr : ColdRows.cold cache D.reads with
            | none => rfl
            | some rs =>
              rw [planResolveSharedAdmission_sound tab cache prov none now _ S T h I hc ht,
                mkOfGTU_nonland prov none now _ T rfl,mkOfGT_eq]
              have hread := h.2.2.2.1
              cases hs : T.st with
              | error e => rw [hd,hs] at hread; exact hread.elim
              | ok st =>
                rw [hd,hs] at hread
                have hTab := ColdRows.cold_sound (h.2.2.2.2 st hs) (I st hs)
                  hread.reads cache (hc D hd) rs hr
                have hg' : (prov && hotGate st) = true := by
                  rwa [readGate_eq hread.reads] at hg
                simp only [RepairGate.guardB,RepairGate.guard,TreeGate.checkedReqB,
                  TextGate.checked,Bool.false_eq_true,ite_false]
                change actionsPlan (itemsActs j (ConflictsStream.items D.reads rs)) =
                  daemonPlan prov none now (.agent (.conflicts j) inp) ⟨T.bytes,T.l,T.st⟩
                rw [hs,daemon_rest prov none now (.conflicts j) inp T.bytes T.l st (Or.inl rfl)]
                simp only [ConflictsStream.items_eq,readItems_eq hread.reads (I st hs),
                  itemsC_eq,itemsT_eq hTab,restActions,hg',ite_true]
                rfl
          · rfl
        | some rs =>
          simp only [planBoundedReads,hd]
          split
          · next hg =>
            rw [planResolveSharedAdmission_sound tab cache prov (some rs) now _ S T h I hc ht,
              mkOfGTU_nonland prov (some rs) now _ T rfl,mkOfGT_eq]
            have hread := h.2.2.2.1
            cases hs : T.st with
            | error e => rw [hd,hs] at hread; exact hread.elim
            | ok st =>
              rw [hd,hs] at hread
              have hg' : (prov && hotGate st) = true := by
                rwa [readGate_eq hread.reads] at hg
              simp only [RepairGate.guardB,RepairGate.guard,TreeGate.checkedReqB,
                TextGate.checked,Bool.false_eq_true,ite_false]
              change actionsPlan (itemsActs j (ConflictsStream.items D.reads rs)) =
                daemonPlan prov (some rs) now (.agent (.conflicts j) inp) ⟨T.bytes,T.l,T.st⟩
              rw [hs]
              rw [daemon_rest prov (some rs) now (.conflicts j) inp T.bytes T.l st (Or.inl rfl)]
              simp only [ConflictsStream.items_eq,readItems_eq hread.reads (I st hs),
                itemsActs_eq,restActions,hg',ite_true]
          · rfl

#print axioms planBoundedReads_eq

/-- Whole-view reads retain flattened documents, never all file graphs. -/
def boundedForgeText (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query) : String :=
  let doc := HeadDocs.doc tab R
  match q with
    | .raws => RawStream.encodeBytes {ReplyRd.src R [] with doc}
    | _ => Mochi.Forge.Wire.encode (OwnerSlim.answerFrom R doc q)

def boundedForgeActs (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query) : List Action :=
  [say (boundedForgeText tab R q ++ "\n")]

theorem boundedForgeActs_eq (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query) :
    boundedForgeActs tab R q = ForgeAllRead.actsCached tab R q := by
  cases q <;> simp only [boundedForgeActs,boundedForgeText,ForgeAllRead.actsCached,OwnerSlim.answerFrom_eq]
  case raws => rw [RawStream.encodeBytes_eq]; rfl

/-- Preserve the HTTP bytes without constructing one list cell per byte. -/
def boundedForgeReply (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query) : ByteArray :=
  responseB 200 "application/json" (boundedForgeText tab R q ++ "\n").toUTF8

theorem boundedForgeReply_eq (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query) :
    boundedForgeReply tab R q = renderB (.forge q) (.acts (ForgeAllRead.actsCached tab R q)) := by
  rw [←boundedForgeActs_eq]
  apply BA.toList_inj
  simp only [boundedForgeReply,responseB_ok,renderB_eq,Http.render,Http.forgeResponse,
    boundedForgeActs,say,List.any_cons,List.any_nil,Bool.false_or,Bool.false_eq_true,
    ite_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]

def stdoutBody (v : UInt8) (s : String) : ByteArray :=
  BCodec.barr.enc s.toUTF8
    (BCodec.encNatB 0 (BCodec.encNatB 1 (BCodec.encNatB 0 ((ByteArray.emptyWithCapacity 65536).push v))))

theorem stdoutBody_eq (v : UInt8) (s : String) : stdoutBody v s = respForB v (.acts [say s]) := by
  apply BA.toList_inj
  simp only [stdoutBody,respForB,respEncB,actionEncB,say,List.length_cons,List.length_nil,
    List.foldl_cons,List.foldl_nil,BCodec.enc_ok,BCodec.encNatB_ok,Codec.barr,Codec.iso]

def boundedForgeProtoReply (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query) (v : UInt8) : ByteArray :=
  responseB 200 "application/octet-stream" (stdoutBody v (boundedForgeText tab R q ++ "\n"))

theorem boundedForgeProtoReply_eq (tab : Option TabI) (R : Rd) (q : Mochi.Forge.Api.Query)
    (body : Bytes) (ws : Bool) :
    boundedForgeProtoReply tab R q (replyVersion body) =
      renderB (.proto body ws) (.acts (ForgeAllRead.actsCached tab R q)) := by
  rw [←boundedForgeActs_eq]
  simp only [boundedForgeProtoReply,boundedForgeActs,stdoutBody_eq,renderB]

def planBoundedForge (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match req with
  | .other (.forge q) => match S.rd with
    | .ok D => ⟨none,[],.acts (boundedForgeActs tab D.reads q)⟩
    | .error _ => planReadsAllCached tab prov rows now req S
  | _ => planReadsAllCached tab prov rows now req S

theorem planBoundedForge_eq (tab prov rows now req S) :
    planBoundedForge tab prov rows now req S = planReadsAllCached tab prov rows now req S := by
  cases req with
  | agent cmd inp => rfl
  | other q =>
    cases q <;> try rfl
    case forge q =>
      cases hr : S.rd with
      | error e => simp only [planBoundedForge,hr]
      | ok D => simp only [planBoundedForge,planReadsAllCached,hr,memoHeads_eq,boundedForgeActs_eq]

#print axioms boundedForgeActs_eq
#print axioms boundedForgeReply_eq
#print axioms stdoutBody_eq
#print axioms boundedForgeProtoReply_eq
#print axioms planBoundedForge_eq
end Mochi.Remote.RdMachine
