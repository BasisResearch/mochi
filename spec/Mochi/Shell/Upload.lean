import Mochi.Remote.Wire

/-! Transport framing only. The versioned request inside MZ1 is unchanged. -/
namespace Mochi.Shell.Upload

@[extern "mochi_pack"]
private opaque pack (b : @& ByteArray) : IO (Option ByteArray)

@[extern "mochi_unpack"]
private opaque unpack (b : @& ByteArray) (size : UInt32) : IO (Option ByteArray)

-- Legacy servers echo the first byte on refusal. Zero cannot trigger an upgrade replay.
private def magic : ByteArray := ⟨#[0, 77, 90, 1]⟩
#guard 0 < Mochi.Remote.version

def framed (b : ByteArray) : Bool := b.extract 0 4 == magic

private def header (n : Nat) : ByteArray :=
  magic ++ ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩

private def declared (b : ByteArray) : Nat :=
  b[4]!.toNat + 256 * (b[5]!.toNat + 256 * (b[6]!.toNat + 256 * b[7]!.toNat))

#guard declared (header 0x12345678) == 0x12345678

/-- Called only for MZ1, after authentication and the wire limit. -/
def decode (b : ByteArray) (cap : Nat) : IO (Except Nat ByteArray) := do
  if b.size ≤ 8 then return .error 400
  let n := declared b
  if n > cap then return .error 413
  if n ≤ b.size then return .error 400
  let some raw ← unpack (b.extract 8 b.size) n.toUInt32 | return .error 400
  if raw.size != n then return .error 400
  return .ok raw

/-- Verify the actual frame locally before sending. Never replay a POST. -/
def encode (raw : ByteArray) : IO ByteArray := do
  if raw.size < 65536 || raw.size > 0xffffffff then return raw
  let some z ← pack raw | return raw
  if z.size + 8 ≥ raw.size then return raw
  let b := header raw.size ++ z
  let .ok check ← decode b raw.size | return raw
  return if check == raw then b else raw

end Mochi.Shell.Upload
