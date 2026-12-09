import Mochi.Remote.Http
import Mochi.Impl.ByteArr

/-!
# Replies written straight into a `ByteArray` (C27-R)

A reply was encoded as a list of bytes (`encodeResp`, `Http.render`), and the daemon then
copied it into a `ByteArray` to send it. A list costs about 24 bytes a byte, so a 31 MB
`workspace new` grew the daemon by 1.5 GB, and a clone of the Cove import (290 MB of
objects) by 13 GB.

`renderB rt r` writes the same bytes into a `ByteArray` as it encodes: the reply's body
through the `BCodec` encoders (`enc_ok`), then the header with its length, then the body.
`renderB_eq`: it is `(Http.render rt r).toByteArray`, so the daemon sends what it sent.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli

/-- `C.action.enc`, appending to a `ByteArray`. -/
def actionEncB (a : Action) (buf : ByteArray) : ByteArray :=
  match a with
  | .out b => BCodec.bytes.enc b (BCodec.encNatB 0 buf)
  | .err m => BCodec.string.enc m (BCodec.encNatB 1 buf)
  | .mkdir d => BCodec.string.enc d (BCodec.encNatB 2 buf)
  | .append f b => BCodec.bytes.enc b (BCodec.string.enc f (BCodec.encNatB 3 buf))
  | .write f b => BCodec.bytes.enc b (BCodec.string.enc f (BCodec.encNatB 4 buf))
  | .appendAfter f b => BCodec.bytes.enc b (BCodec.string.enc f (BCodec.encNatB 5 buf))
  | .rmtree d => BCodec.string.enc d (BCodec.encNatB 6 buf)
  | .exit n => BCodec.nat.enc n (BCodec.encNatB 7 buf)

theorem actionEncB_ok (a : Action) (buf : ByteArray) :
    (actionEncB a buf).toList = buf.toList ++ C.action.enc a := by
  cases a <;> simp [actionEncB, C.action, BCodec.enc_ok, BCodec.encNatB_ok, List.append_assoc]

/-- `C.resp.enc`, appending to a `ByteArray`. -/
def respEncB (r : Resp) (buf : ByteArray) : ByteArray :=
  match r with
  | .acts ms => ms.foldl (fun b a => actionEncB a b) (BCodec.encNatB ms.length (BCodec.encNatB 0 buf))
  | .store o l => BCodec.bytes.enc l (BCodec.bytes.enc o (BCodec.encNatB 1 buf))
  | .fail m => BCodec.string.enc m (BCodec.encNatB 2 buf)

theorem foldl_actionEncB (ms : List Action) (buf : ByteArray) :
    (ms.foldl (fun b a => actionEncB a b) buf).toList = buf.toList ++ ms.flatMap C.action.enc := by
  induction ms generalizing buf with
  | nil => simp
  | cons a ms ih => simp [ih, actionEncB_ok, List.append_assoc]

theorem respEncB_ok (r : Resp) (buf : ByteArray) :
    (respEncB r buf).toList = buf.toList ++ C.resp.enc r := by
  cases r <;> simp [respEncB, C.resp, Codec.list, foldl_actionEncB, BCodec.enc_ok, BCodec.encNatB_ok,
    List.append_assoc]

/-- `respFor v r` as a `ByteArray`. -/
def respForB (v : UInt8) (r : Resp) : ByteArray := respEncB r ((ByteArray.emptyWithCapacity 65536).push v)

theorem respForB_ok (v : UInt8) (r : Resp) : (respForB v r).toList = respFor v r := by
  simp [respForB, respEncB_ok, respFor]

theorem toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [BA.toList_eq, ByteArray.data_append]

theorem toList_toByteArray (l : List UInt8) : l.toByteArray.toList = l := BA.toList_toByteArray l

theorem size_eq_length (a : ByteArray) : a.size = a.toList.length := by
  rw [BA.toList_eq]; exact (Array.length_toList).symm

/-- `Http.response` with a `ByteArray` body. -/
def responseB (code : Nat) (ctype : String) (body : ByteArray) : ByteArray :=
  (s!"HTTP/1.1 {code} {Http.reason code}\r\nContent-Type: {ctype}\r\nContent-Length: {body.size}\r\n" ++
    "Cache-Control: no-store\r\nConnection: close\r\n\r\n").toUTF8 ++ body

theorem responseB_ok (code : Nat) (ctype : String) (body : ByteArray) :
    (responseB code ctype body).toList = Http.response code ctype body.toList := by
  simp only [responseB, Http.response, toList_append, size_eq_length]

/-- `Http.render`, as the bytes the daemon sends: a protocol reply written straight into the
array, any other reply (a forge answer, a fixed page) copied as before. -/
def renderB : Http.Route → Resp → ByteArray
  | .proto b _, r => responseB 200 "application/octet-stream" (respForB (replyVersion b) r)
  | rt, r => (Http.render rt r).toByteArray

/-- **`renderB` sends what `Http.render` renders.** -/
theorem renderB_eq (rt : Http.Route) (r : Resp) : (renderB rt r).toList = Http.render rt r := by
  cases rt with
  | proto b w => simp only [renderB, Http.render, responseB_ok, respForB_ok]
  | _ => simp only [renderB, toList_toByteArray]

end Mochi.Remote
