import CoveLink.Link

open CoveLink.Link Mochi.Link

def main : IO Unit := do
  let arg := String.ofList (List.replicate 65536 'x')
  let spec := utf8 (Lean.Json.mkObj [("cmd", Lean.toJson #[arg])]).compress
  -- The old sender emitted this single datagram. The daemon read 2,048 bytes.
  let old := datagram 1 0 [.opn 1 spec]
  unless old.size > 2048 && (Wire.unpackB (old.extract 0 2048)).isNone do
    throw (IO.userError "expected the old open request to be undecodable after truncation")
  let (localMessages, rest) := CoveLink.Hold.drain (CoveLink.Hold.msgBytes 0 [.opn 1 spec])
  unless localMessages.size == 1 && rest.isEmpty do
    throw (IO.userError "large open request did not survive the Unix stream framing")
  let frames := openFrames 1 spec
  let mut pending := none
  let mut result := none
  -- Reverse delivery order and duplicate the last piece before the first.
  for f in #[frames.back!] ++ frames.reverse do
    let packet := datagram 1 0 [f]
    unless packet.size ≤ 1200 do throw (IO.userError "open datagram exceeds MTU")
    let some decoded := Wire.unpackB packet | throw (IO.userError "invalid open datagram")
    let [.opn _ piece] := decoded.frames | throw (IO.userError "missing open frame")
    match collectOpen pending 0 piece with
    | .error why => throw (IO.userError why)
    | .ok (p, bytes) =>
      pending := p
      result := bytes
  unless pending.isNone && result == some spec do
    throw (IO.userError "open request did not reassemble")
  let short := utf8 "{}"
  unless (openFrames 1 short).size == 1 do
    throw (IO.userError "short open request was split")
  IO.println "64 KiB open request: reproduced truncation, verified framing and reassembly"
