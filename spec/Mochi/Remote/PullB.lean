import Mochi.Remote.WireB
import Mochi.Remote.PlanT
import Mochi.Impl.Fast.LoadB

/-! Native pull answers, with the old list protocol as their specification.
Only the requested raw-file prefixes/suffixes are inspected. No loaded state
or store-wide operation environment is constructed. Protocol and HTTP replies
are encoded into one capacity-sized buffer; empty/full slices share their input.
`answer_eq`, `reply_eq`, and `renderReply_eq` preserve the complete old answer,
including prefix rejection and version selection, without extra hypotheses. -/
namespace Mochi.Remote.PullB
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def prefixB (small : Bytes) (big : ByteArray) : Bool :=
  decide (small.length ≤ big.size) && eqB small.toByteArray (big.extract 0 small.length)

theorem prefix_eq (small : Bytes) (big : ByteArray) :
    prefixB small big = small.isPrefixOf big.toList := by
  apply Bool.eq_iff_iff.mpr
  simp only [prefixB, Bool.and_eq_true, decide_eq_true_eq, eqB_iff,
    BA.toList_toByteArray, BA.toList_extract, List.drop_zero, Nat.sub_zero]
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    constructor
    · have := congrArg List.length h
      simp only [List.length_take, BA.length_toList] at this
      omega
    · exact h

def suffix (b : ByteArray) (n : Nat) : ByteArray :=
  if n = 0 then b else b.extract n b.size

theorem suffix_eq (b : ByteArray) (n : Nat) : (suffix b n).toList = b.toList.drop n := by
  by_cases h : n = 0
  · simp [suffix, h]
  · simp only [suffix, h, ↓reduceIte, BA.toList_extract, ← BA.length_toList]
    rw [← List.length_drop, List.take_length]

inductive Answer where
  | store (objects log : ByteArray)
  | fail (message : String)

def Answer.toResp : Answer → Resp
  | .store o l => .store o.toList l.toList
  | .fail m => .fail m

def takeBytes (b : ByteArray) (n : Nat) : ByteArray :=
  if b.size ≤ n then b else b.extract 0 n

theorem takeBytes_eq (b : ByteArray) (n : Nat) : (takeBytes b n).toList = b.toList.take n := by
  by_cases h : b.size ≤ n
  · simp only [takeBytes, h, ↓reduceIte]
    exact (List.take_of_length_le (by simpa using h)).symm
  · simp [takeBytes, h, BA.toList_extract]

def answer (n : Nat) (h log : Bytes) (co cl : ByteArray) : Answer :=
  if prefixB log cl && decide (n ≤ co.size) && objHashB (takeBytes co n) == h then
    .store (suffix co n) (suffix cl log.length)
  else .fail "the local store has changes the remote does not (it is not a prefix of the remote's); clone again\n"

theorem answer_eq (n : Nat) (h log : Bytes) (co cl : ByteArray) :
    (answer n h log co cl).toResp = pullReply n h log co.toList cl.toList := by
  simp only [answer, prefix_eq, objHashB_eq, takeBytes_eq, ← BA.length_toList, pullReply]
  split <;> simp only [Answer.toResp, suffix_eq]

def encodeInto (v : UInt8) (a : Answer) (buf : ByteArray) : ByteArray :=
  match a with
  | .store o l => BCodec.barr.enc l (BCodec.barr.enc o (BCodec.encNatB 1 (buf.push v)))
  | .fail m => BCodec.string.enc m (BCodec.encNatB 2 (buf.push v))

theorem encodeInto_ok (v : UInt8) (a : Answer) (buf : ByteArray) :
    (encodeInto v a buf).toList = buf.toList ++ respFor v a.toResp := by
  cases a <;> simp [encodeInto, BCodec.enc_ok, BCodec.encNatB_ok,
    Answer.toResp, respFor, C.resp, Codec.barr, Codec.iso, List.append_assoc]

def bodySize (v : UInt8) : Answer → Nat
  | .store o l => 1 + (Codec.encNat 1).length + (Codec.encNat o.size).length + o.size +
      (Codec.encNat l.size).length + l.size
  | .fail m => (respFor v (.fail m)).length

theorem bodySize_ok (v : UInt8) (a : Answer) : bodySize v a = (respFor v a.toResp).length := by
  cases a <;> simp [bodySize, Answer.toResp, respFor, C.resp, Codec.bytes, ← BA.length_toList]
  <;> omega

def bytes (v : UInt8) (a : Answer) : ByteArray :=
  encodeInto v a (.emptyWithCapacity (bodySize v a))

theorem bytes_ok (v : UInt8) (a : Answer) : (bytes v a).toList = respFor v a.toResp := by
  simp [bytes, encodeInto_ok]

def httpHead (size : Nat) : ByteArray :=
  let code : Nat := 200
  let ctype := "application/octet-stream"
  (s!"HTTP/1.1 {code} {Http.reason code}\r\nContent-Type: {ctype}\r\nContent-Length: {size}\r\n" ++
    "Cache-Control: no-store\r\nConnection: close\r\n\r\n").toUTF8

def render (rt : Http.Route) (a : Answer) : ByteArray :=
  match rt with
  | .proto b _ =>
    let v := replyVersion b
    let head := httpHead (bodySize v a)
    encodeInto v a (ByteArray.emptyWithCapacity (head.size + bodySize v a) ++ head)
  | _ => renderB rt a.toResp

theorem empty_toList (n : Nat) : (ByteArray.emptyWithCapacity n).toList = [] := by simp

theorem render_ok (rt : Http.Route) (a : Answer) : (render rt a).toList = Http.render rt a.toResp := by
  cases rt with
  | proto b w =>
    simp only [render, encodeInto_ok, toList_append, empty_toList,
      List.nil_append, httpHead, bodySize_ok, Http.render, Http.response]
  | _ => simpa only [render] using renderB_eq _ a.toResp

theorem render_eq (rt : Http.Route) (a : Answer) : render rt a = renderB rt a.toResp := by
  apply BA.toList_inj
  rw [render_ok, renderB_eq]

end Mochi.Remote.PullB

namespace Mochi.Remote.PullB
open Mochi.Impl Mochi.Impl.Fast

def reply (v : UInt8) (n : Nat) (h log : Bytes) (co cl : ByteArray) : ByteArray :=
  bytes v (answer n h log co cl)

theorem reply_eq (v : UInt8) (n : Nat) (h log : Bytes) (co cl : ByteArray) :
    reply v n h log co cl = respForB v (pullReply n h log co.toList cl.toList) := by
  apply BA.toList_inj
  simp only [reply, bytes_ok, answer_eq, respForB_ok]

def renderReply (rt : Http.Route) (n : Nat) (h log : Bytes) (co cl : ByteArray) : ByteArray :=
  render rt (answer n h log co cl)

theorem renderReply_eq (rt : Http.Route) (n : Nat) (h log : Bytes) (co cl : ByteArray) :
    renderReply rt n h log co cl = renderB rt (pullReply n h log co.toList cl.toList) := by
  rw [renderReply, render_eq, answer_eq]

end Mochi.Remote.PullB

namespace Mochi.Remote.PullB

def onT (rt : Http.Route) (req : Req) (S : SnapT) : Option ByteArray :=
  match req with
  | .pull n h log => some (renderReply rt n h log S.bytes S.l)
  | _ => none

theorem onT_eq (now : Nat) (rt : Http.Route) (req : Req) (S : SnapT) (wire : ByteArray)
    (hw : onT rt req S = some wire) :
    (readBT now req S).batch = none ∧ (readBT now req S).server = [] ∧
      renderB rt (readBT now req S).reply = wire := by
  cases req with
  | pull n h log =>
    simp only [onT, Option.some.injEq] at hw
    subst wire
    exact ⟨rfl, rfl, (renderReply_eq rt n h log S.bytes S.l).symm⟩
  | _ => simp [onT] at hw

end Mochi.Remote.PullB
