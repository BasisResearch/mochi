import Mochi.Link.Wire
import Mochi.Link.Impl
import CoveLink.Sys
import Lean.Data.Json
import Std.Sync.Mutex

/-!
# `cove-link hold` and `attach` (L3): a session's pty, held on its host

`hold` runs the session's program on a pty (the C shim, D6), keeps its output
in the engine's ring (`Mochi.Link.Impl.ITx`, `graced`: 8 MiB; the oldest byte
goes only after `grace` without acks), and serves clients on a Unix socket
(mode 0600, same uid only) in the session's directory. `attach` is the local
client: raw mode, the ring's replay, then live output, keystrokes and resizes.

Both sides speak the link's frames (`Mochi.Link.Wire`), length-prefixed over
the socket (`frameMsg`/`takeMsg`), the same as the ssh fallback. The out
stream's sender is the proved engine; each client's input stream is received
by the proved receiver (`IRx`), so a client's keystrokes reach the program
once, in order.

`Ctrl-]` then `d` detaches `attach`; `Ctrl-]` twice sends one `Ctrl-]`.

The session directory, `$COVE_LINK_DIR/<session>` (default
`~/.cache/cove-link`), holds `sock` and `info.json` (`{pid, cmd, cwd,
status: running | exited, code}`).
-/

namespace CoveLink.Hold

open Lean Mochi.Link Mochi.Link.Impl CoveLink.Sys

def streamIn : Nat := 0
def streamOut : Nat := 2
def chunk : Nat := 1100

def baseDir : IO System.FilePath := do
  if let some d := (← IO.getEnv "COVE_LINK_DIR").filter (· ≠ "") then return d
  return (((← IO.getEnv "HOME").getD "/tmp") : System.FilePath) / ".cache" / "cove-link"

def sessDir (sess : String) : IO System.FilePath := return (← baseDir) / sess

def msgBytes (seq : Nat) (fs : List Wire.Frame) : ByteArray :=
  ⟨(Wire.frameMsg (Wire.pack { link := 0, seq, frames := fs })).toArray⟩

/-- Data frames of at most `chunk` bytes each, consecutive (a burst: `recvData_chunks`). -/
def dataFrames (stream lo off : Nat) (bs : List UInt8) : List Wire.Frame :=
  if bs.length ≤ chunk then [.data 0 stream lo off bs]
  else .data 0 stream lo off (bs.take chunk) :: dataFrames stream lo (off + chunk) (bs.drop chunk)
termination_by bs.length
decreasing_by simp only [List.length_drop]; have : chunk = 1100 := rfl; omega

/-- Split a byte buffer into whole messages (decoded) and the rest. -/
partial def drain (buf : List UInt8) (acc : Array Wire.Datagram := #[]) : Array Wire.Datagram × List UInt8 :=
  match Wire.takeMsg buf with
  | none => (acc, buf)
  | some (m, rest) =>
    match Wire.unpack m with
    | some d => drain rest (acc.push d)
    | none => drain rest acc   -- tolerated: a garbled message is skipped

/-! ## The holder -/

structure Client where
  id : Nat
  fd : UInt32
  /-- Outbound messages; a writer task drains it, so a slow client blocks nobody. -/
  queue : IO.Ref (Array ByteArray)
  queued : IO.Ref Nat
  alive : IO.Ref Bool
  /-- This client's input stream, received by the proved receiver. -/
  inRx : IO.Ref IRx

structure State where
  tx : ITx UInt8 := {}
  clients : Array Client := #[]
  nextClient : Nat := 1
  seq : Nat := 0
  exitCode : Option Nat := none

def outCfg : Cfg := { policy := .graced, cap := 8 * 1024 * 1024, grace := 30000, rto := 1000 }

/-- A client whose queue passes this is dropped (it can attach again and replay). -/
def maxQueued : Nat := 16 * 1024 * 1024

def enqueue (c : Client) (b : ByteArray) : IO Unit := do
  unless ← c.alive.get do return
  let q ← c.queued.modifyGet fun n => (n + b.size, n + b.size)
  if q > maxQueued then
    c.alive.set false
  else
    c.queue.modify (·.push b)

def writerLoop (c : Client) : IO Unit := do
  while ← c.alive.get do
    let batch ← c.queue.modifyGet fun q => (q, #[])
    if batch.isEmpty then IO.sleep 2; continue
    for b in batch do
      try fdWrite c.fd b catch _ => c.alive.set false
      let _ ← c.queued.modifyGet fun n => ((), n - b.size)
  try fdClose c.fd catch _ => pure ()

def writeInfo (dir : System.FilePath) (fields : List (String × Json)) : IO Unit := do
  let tmp := dir / "info.json.tmp"
  IO.FS.writeFile tmp (Json.compress (Json.mkObj fields) ++ "\n")
  IO.FS.rename tmp (dir / "info.json")

def hold (sess : String) (cwd : String) (rows cols : UInt16) (argv : Array String) : IO UInt32 := do
  let dir ← sessDir sess
  IO.FS.createDirAll dir
  let sockPath := (dir / "sock").toString
  -- One holder per session: a socket that answers means it is taken.
  if (← (unixConnect sockPath).toBaseIO) matches .ok _ then
    IO.eprintln s!"cove-link: session {sess} is already held"; return 2
  let pty ← ptySpawnEnv argv cwd [("COVE_SESSION", sess), ("COVE", "1")] rows cols
  let info := fun (status : String) (code : Option Nat) =>
    writeInfo dir ([("session", toJson sess), ("pid", toJson pty.pid.toNat), ("cmd", toJson argv), ("cwd", toJson cwd),
      ("status", toJson status)] ++ (match code with | some c => [("code", toJson c)] | none => []))
  info "running" none
  let lfd ← unixListen sockPath
  let me ← getUid
  let st ← Std.Mutex.new ({} : State)
  -- Broadcast a message to every live client.
  let broadcast := fun (s : State) (fs : List Wire.Frame) => do
    for c in s.clients do enqueue c (msgBytes s.seq fs)
    return { s with seq := s.seq + 1 }
  -- The pty: output into the ring and out to the clients; EOF is the exit.
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      let b ← try fdRead pty.fd 8192 catch _ => pure ByteArray.empty
      if b.isEmpty then break
      let mut pending := b.toList
      while !pending.isEmpty do
        let now ← IO.monoMsNow
        let progressed ← st.atomically do
          let s ← get
          let hi0 := s.tx.hi
          let lo0 := s.tx.lo
          let mut tx := s.tx
          let mut taken := 0
          for x in pending do
            let (t, ok) := tx.write' outCfg now x
            tx := t
            if ok then taken := taken + 1 else break
          if taken == 0 then set { s with tx := tx }; return 0
          let s ← broadcast { s with tx := tx } (dataFrames streamOut tx.lo hi0 (pending.take taken))
          let _ := lo0
          set s
          return taken
        if progressed == 0 then IO.sleep 20   -- the ring is full and a client is acking: hold the program back
        pending := pending.drop progressed
    let code ← ptyWait pty (block := true)
    info "exited" code
    st.atomically do
      let s ← get
      let s ← broadcast { s with exitCode := code } [.exit 0 (code.getD 255)]
      set s
  -- Clients.
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      let (fd, uid) ← try unixAccept lfd catch _ => break
      if uid != me then fdClose fd; continue
      let c : Client := { id := 0, fd, queue := ← IO.mkRef #[], queued := ← IO.mkRef 0, alive := ← IO.mkRef true,
                          inRx := ← IO.mkRef {} }
      let c ← st.atomically do
        let s ← get
        let c := { c with id := s.nextClient }
        set { s with clients := s.clients.push c, nextClient := s.nextClient + 1 }
        return c
      let _ ← IO.asTask (prio := .dedicated) (writerLoop c)
      let _ ← IO.asTask (prio := .dedicated) do
        let mut buf : List UInt8 := []
        repeat
          let b ← try fdRead c.fd 65536 catch _ => pure ByteArray.empty
          if b.isEmpty then break
          let (msgs, rest) := drain (buf ++ b.toList)
          buf := rest
          for d in msgs do
            for f in d.frames do
              match f with
              | .hello _ inc =>
                -- A (re)attach: a fresh input stream for this client incarnation.
                c.inRx.set { inc }
              | .ack _ s inc next =>
                if s == streamOut then
                  let now ← IO.monoMsNow
                  st.atomically do
                    let s0 ← get
                    let first := s0.tx.peer < inc
                    let tx := s0.tx.recvAck now inc next
                    set { s0 with tx := tx }
                    if first then
                      -- Replay the ring from where this client is (a gap first if it is behind `lo`).
                      let from_ := max tx.lo next
                      let bs := tx.held.drop (from_ - tx.lo)
                      let fs := if bs.isEmpty then [Wire.Frame.data 0 streamOut tx.lo from_ []] else dataFrames streamOut tx.lo from_ bs
                      enqueue c (msgBytes s0.seq (fs ++ (match s0.exitCode with | some k => [.exit 0 k] | none => [])))
              | .data _ s lo off bs =>
                if s == streamIn then
                  let (r, evs) := (← c.inRx.get).recvData lo off bs
                  c.inRx.set r
                  let bytes := evs.filterMap fun e => match e with | .data x => some x | .gap _ => none
                  unless bytes.isEmpty do
                    try fdWrite pty.fd ⟨bytes.toArray⟩ catch _ => pure ()
              | .resize _ r k => try ptyResize pty.fd r.toUInt16 k.toUInt16 catch _ => pure ()
              | _ => pure ()
        c.alive.set false
        st.atomically do modify fun s => { s with clients := s.clients.filter (·.id != c.id) }
  -- Stay while the program runs, or while anyone is attached after it exits.
  repeat
    IO.sleep 200
    let s ← st.atomically get
    if s.exitCode.isSome && s.clients.isEmpty then break
  try IO.FS.removeFile sockPath catch _ => pure ()
  fdClose lfd
  return 0

/-! ## The local client -/

def attach (sess : String) : IO UInt32 := do
  let dir ← sessDir sess
  let fd ← try unixConnect (dir / "sock").toString catch _ => do
    IO.eprintln s!"cove-link: no session {sess} here (cove-link ls)"; return 2
  let inc := (← IO.monoNanosNow) / 1000 % (2 ^ 48) + 1
  let saved ← (termRaw 0).toBaseIO
  let restore := do if let .ok sv := saved then try termRestore 0 sv catch _ => pure ()
  let send := fun (seq : Nat) (fs : List Wire.Frame) => fdWrite fd (msgBytes seq fs)
  let size0 ← (termSize 1).toBaseIO
  send 0 ([.hello 0 inc, .ack 0 streamOut inc 0] ++
    (match size0 with | .ok (r, c) => [.resize 0 r.toNat c.toNat] | .error _ => []))
  let done ← IO.mkRef (none : Option Nat)
  let wlock ← Std.Mutex.new (0 : Nat)   -- serialises writes to the socket; holds `seq`
  let sendL : List Wire.Frame → IO Unit := fun fs => wlock.atomically (m := IO) do
    let s ← get; set (s + 1); (monadLift (send (s + 1) fs : IO Unit) : Std.AtomicT Nat IO Unit)
  -- Keystrokes: the in stream, offsets from 0 for this incarnation.
  let _ ← IO.asTask (prio := .dedicated) do
    let mut off := 0
    let mut esc := false
    repeat
      let b ← try fdRead 0 1024 catch _ => pure ByteArray.empty
      if b.isEmpty then break
      let mut out : Array UInt8 := #[]
      let mut detach := false
      for x in b.toList do
        if esc then
          esc := false
          if x == 0x64 then detach := true; break   -- Ctrl-] d
          else out := out.push x
        else if x == 0x1d then esc := true
        else out := out.push x
      unless out.isEmpty do
        try sendL [.data 0 streamIn 0 off out.toList] catch _ => break
        off := off + out.size
      if detach then done.set (some 0); break
  -- Resizes: poll the terminal's size.
  let _ ← IO.asTask (prio := .dedicated) do
    let mut last := size0.toOption
    while (← done.get).isNone do
      IO.sleep 300
      let now := (← (termSize 1).toBaseIO).toOption
      if now != last then
        if let some (r, c) := now then try sendL [.resize 0 r.toNat c.toNat] catch _ => pure ()
        last := now
  -- Output.
  let _ ← IO.asTask (prio := .dedicated) do
    let mut rx : IRx := { inc }
    let mut buf : List UInt8 := []
    repeat
      let b ← try fdRead fd 65536 catch _ => pure ByteArray.empty
      if b.isEmpty then
        if (← done.get).isNone then done.set (some 0)
        break
      let (msgs, rest) := drain (buf ++ b.toList)
      buf := rest
      for d in msgs do
        for f in d.frames do
          match f with
          | .data _ s lo off bs =>
            if s == streamOut then
              let (r, evs) := rx.recvData lo off bs
              rx := r
              let mut out : Array UInt8 := #[]
              for e in evs do
                match e with
                | .data x => out := out.push x
                | .gap n => out := out ++ s!"\r\n[cove-link: {n} bytes of earlier output were dropped]\r\n".toUTF8.toList.toArray
              unless out.isEmpty do try fdWrite 1 ⟨out⟩ catch _ => pure ()
          | .exit _ code =>
            try fdWrite 1 s!"\r\n[cove-link: {sess} exited ({code})]\r\n".toUTF8 catch _ => pure ()
            done.set (some code)
          | _ => pure ()
      try sendL [.ack 0 streamOut rx.inc rx.next] catch _ => pure ()
  repeat
    IO.sleep 20
    if (← done.get).isSome then break
  restore
  fdClose fd
  return 0

/-- The sessions held on this host. -/
def ls : IO Unit := do
  let base ← baseDir
  unless ← base.pathExists do return
  for e in ← base.readDir do
    let info := e.path / "info.json"
    if ← info.pathExists then
      let j := (Json.parse (← IO.FS.readFile info)).toOption.getD Json.null
      let st := (j.getObjValAs? String "status").toOption.getD "?"
      let live ← (unixConnect (e.path / "sock").toString).toBaseIO
      if let .ok fd := live then fdClose fd
      let st := if st == "running" && !(live matches .ok _) then "lost (holder gone)" else st
      IO.println s!"{e.fileName}\t{st}\t{(j.getObjVal? "cmd").toOption.map Json.compress |>.getD ""}"

end CoveLink.Hold
