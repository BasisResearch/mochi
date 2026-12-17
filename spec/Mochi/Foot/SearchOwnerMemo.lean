import Mochi.Foot.BoundedReadPlan

namespace Mochi.Foot.SearchOwnerMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
  Mochi.Forge Mochi.Forge.Repo Mochi.Remote

/-- One index per search, forced only when a matching line needs an owner. -/
@[noinline] def index (R : Rd) : Thunk Mochi.Forge.Fast.OwnerIx :=
  Thunk.mk fun _ => OwnerSlim.build R

theorem index_get (R : Rd) : (index R).get = OwnerSlim.build R := rfl

def search (R : Rd) (doc : Nat → Option Lines.Doc) (needle : String) : List Views.Hit :=
  let ix := index R
  Views.searchLines {ReplyRd.src R [] with doc}
    (fun p x => ix.get[(p,x)]?) needle

theorem search_eq (R : Rd) (doc : Nat → Option Lines.Doc) (needle : String) :
    search R doc needle = OwnerSlim.search R doc needle := rfl

def answerFrom (R : Rd) (doc : Nat → Option Lines.Doc) : Api.Query → Wire.Answer
  | .search n =>
    let src := {ReplyRd.src R [] with doc}
    .search n (Views.searchPaths src n) ((search R doc n).map (Api.hitOut src))
  | q => OwnerSlim.answerFrom R doc q

theorem answerFrom_eq (R : Rd) (doc : Nat → Option Lines.Doc) (q : Api.Query) :
    answerFrom R doc q = OwnerSlim.answerFrom R doc q := by
  cases q <;> rfl

def text (tab : Option TabI) (R : Rd) : Api.Query → String
  | q@(.search _) => Wire.encode (answerFrom R (HeadDocs.doc tab R) q)
  | q => RdMachine.boundedForgeText tab R q

theorem text_eq (tab : Option TabI) (R : Rd) (q : Api.Query) :
    text tab R q = RdMachine.boundedForgeText tab R q := by
  cases q <;> rfl

@[noinline] def reply (tab : Option TabI) (R : Rd) (q : Api.Query) : ByteArray :=
  responseB 200 "application/json" (text tab R q ++ "\n").toUTF8

theorem reply_eq (tab : Option TabI) (R : Rd) (q : Api.Query) :
    reply tab R q = RdMachine.boundedForgeReply tab R q := by
  simp only [reply,text_eq,RdMachine.boundedForgeReply]

@[noinline] def protoReply (tab : Option TabI) (R : Rd) (q : Api.Query) (v : UInt8) : ByteArray :=
  responseB 200 "application/octet-stream" (RdMachine.stdoutBody v (text tab R q ++ "\n"))

theorem protoReply_eq (tab : Option TabI) (R : Rd) (q : Api.Query) (v : UInt8) :
    protoReply tab R q v = RdMachine.boundedForgeProtoReply tab R q v := by
  simp only [protoReply,text_eq,RdMachine.boundedForgeProtoReply]

#print axioms index_get
#print axioms search_eq
#print axioms answerFrom_eq
#print axioms text_eq
#print axioms reply_eq
#print axioms protoReply_eq
end Mochi.Foot.SearchOwnerMemo
