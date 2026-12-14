import Mochi.Remote.PullDense

/-! Native original-body comparisons; no reference calls the substituted apply. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Crash.ArrayWal Hash.Sha256 Hash.Sha256.Fast

namespace Reference
def apply (lo ll : ByteArray) : RespB → Option BatchB × List Action
  | .store so sl =>
    if so.isEmpty && sl.isEmpty then (none, [say "already up to date\n"])
    else if h : validStream so && validStream sl then
      match PullHash.checkLoad (PullClientB.appendShared lo so) (PullClientB.appendShared ll sl) with
      | .ok _ =>
        let rs := (readFramesB sl 0).1
        have ok : validStream so = true ∧ validStream sl = true := by
          simpa only [Bool.and_eq_true] using h
        (some ⟨so, sl, (validB_iff so).mp (by simpa only [validStream_eq] using ok.1),
          (validB_iff sl).mp (by simpa only [validStream_eq] using ok.2)⟩,
          [say s!"pulled {rs.length} records\n"])
      | .error e => (none, [.err s!"refusing the remote's store: {e}\n", .exit exitFailed])
    else (none, [.err "refusing the remote's store: torn frames\n", .exit exitFailed])
  | .fail m => (none, [.err m, .exit exitFailed])
  | .acts _ => (none, [.err "unexpected reply from the remote\n", .exit exitFailed])

theorem apply_eq (lo ll : ByteArray) (r : RespB) : apply lo ll r = PullHash.apply lo ll r := by
  rfl

def build (bs : List ByteArray) : Option FObjs :=
  (bs.foldlM Sha256R.put ⟨{},{}⟩).map (·.objects)

theorem build_eq (bs : List ByteArray) : build bs = Sha256R.build bs := rfl
end Reference

def payload (seed count : Nat) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity count
  for i in [:count] do
    bytes := bytes.push ((seed * 97 + i * 71 + i / 13).toUInt8)
  return bytes

def check (label : String) (a b : ByteArray) : IO Unit := do
  unless eqB a b do throw (IO.userError s!"mismatch {label}")

def encode (p : Option BatchB × List Action) : ByteArray :=
  ((Codec.option (Codec.prod Codec.bytes Codec.bytes)).enc
    (p.1.map fun b => (b.objs.toList, b.recs.toList)) ++ (Codec.list C.action).enc p.2).toByteArray

def checkPlans (a b : Option BatchB × List Action) : IO Unit := do
  match a.1, b.1 with
  | none, none => pure ()
  | some x, some y =>
    check "batch objects" x.objs y.objs
    check "batch records" x.recs y.recs
  | _, _ => throw (IO.userError "batch admission mismatch")
  check "actions" ((Codec.list C.action).enc a.2).toByteArray
    ((Codec.list C.action).enc b.2).toByteArray

def main (args : List String) : IO UInt32 := do
  if let ["store", path] := args then
    let o ← IO.FS.readBinFile (path ++ "/.mochi/objects")
    let l ← IO.FS.readBinFile (path ++ "/.mochi/log")
    let old := Reference.apply .empty .empty (.store o l)
    let new := PullDense.apply .empty .empty (.store o l)
    checkPlans old new
    IO.println "full archive mismatches 0"
    return 0
  let mut count := 0
  let sizes := (List.range 257) ++ [511,512,513,1023,1024,1025,4095,4096,4097,65535,65536,65537]
  for size in sizes do
    for seed in [0,1,17,255] do
      let bytes := payload seed size
      check "sha256" (Sha256R.sha256 bytes) (Sha256Dense.sha256 bytes)
      count := count + 1
  for seed in [:128] do
    let bytes := payload seed 129
    for off in [0,1,31,63,64,65,128,129,4096] do
      let old := Fast.wordsAt bytes off
      let new := Sha256Dense.wordsAt bytes off
      unless old == new do throw (IO.userError "word reader mismatch")
      unless Fast.schedule old == Sha256Dense.schedule new do throw (IO.userError "schedule mismatch")
      let h : St := Vector.ofFn fun i => (seed * 1664525 + i.val * 1013904223).toUInt32
      unless Sha256R.compressR h old == Sha256Dense.compress h new do
        throw (IO.userError "compression mismatch")
      count := count + 3
  let chunks := [ByteArray.empty, payload 3 1, payload 7 64, payload 255 1025]
  for a in chunks do
    for b in chunks do
      for bs in [[], [a], [a,b], [a,b,a], [b,a,b,a]] do
        let old := (Reference.build bs).map fun o => o.objs.map fun kv => (kv.1, kv.2.toList)
        let new := (Sha256Dense.build bs).map fun o => o.objs.map fun kv => (kv.1, kv.2.toList)
        unless old == new do throw (IO.userError "object builder mismatch")
        count := count + 1
  let o : CObj := ⟨1, [], [], ⟨"clone-test", "valid empty change"⟩, [], []⟩
  let body := (cobjC.enc o).toByteArray
  let obj := frameB body
  let hash := objHashB body
  let log := (writeRecords Codec.bytes [.submit hash, .land 1]).toByteArray
  let corpora := [ByteArray.empty, obj, obj ++ obj, frameB (payload 1 5), obj ++ payload 2 1]
  let logs := [ByteArray.empty, log, log ++ log,
    (writeRecords Codec.bytes [.land 99]).toByteArray,
    (writeRecords Codec.bytes [.submit [], .land 1]).toByteArray,
    log ++ payload 99 1]
  for ob in corpora do
    for lb in logs do
      for baseBytes in [ByteArray.empty, payload 3 1] do
        let r := RespB.store ob lb
        check "refusals and batches" (encode (Reference.apply baseBytes .empty r))
          (encode (PullDense.apply baseBytes .empty r))
        count := count + 1
  for r in [RespB.fail "", RespB.fail "unchanged error", RespB.acts []] do
    check "nonstore reply" (encode (Reference.apply .empty .empty r))
      (encode (PullDense.apply .empty .empty r))
    count := count + 1
  IO.println s!"native comparisons {count}; mismatches 0"
  return 0
