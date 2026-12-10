import CoveLink.Sys

/-! Tests of every function in the Cove link's C shim (`c/cove_link.c`;
contracts in `docs/TCB.md`, "cove-link"). `lake exe linkshim_test`. -/

open CoveLink.Sys

def check (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then IO.println s!"ok   {name}" else
    IO.eprintln s!"FAIL {name} {detail}"; IO.Process.exit 1

/-- Read from `fd` until `p` holds of what was read, or about 5 s pass. -/
partial def readUntil (fd : UInt32) (p : String → Bool) (acc : String := "") (n : Nat := 0) : IO String := do
  if p acc || n > 200 then return acc
  let t ← IO.asTask (prio := .dedicated) (fdRead fd 4096)
  let start ← IO.monoMsNow
  while !(← IO.hasFinished t) && (← IO.monoMsNow) - start < 5000 do IO.sleep 5
  if !(← IO.hasFinished t) then return acc
  match t.get with
  | .ok b => if b.isEmpty then return acc else readUntil fd p (acc ++ String.fromUTF8! b) (n + 1)
  | .error _ => return acc

def main : IO UInt32 := do
  let tmp := "/tmp/cove-shim-test-" ++ toString (← IO.monoNanosNow)
  IO.FS.createDirAll tmp
  -- cove_pty_spawn: size, cwd, controlling terminal, extra environment
  let p ← ptySpawnEnv #["sh", "-c", "stty size; pwd; tty >/dev/null && echo TTY; echo V=$COVE_T; read x; echo got:$x; exit 7"]
    tmp [("COVE_T", "v1")] 24 80
  let o ← readUntil p.fd (fun s => (s.splitOn "V=v1").length > 1)
  check "pty_spawn: window size 24x80" ((o.splitOn "24 80").length > 1) o
  check "pty_spawn: cwd" ((o.splitOn "cove-shim-test").length > 1) o
  check "pty_spawn: stdin is the pty (controlling tty)" ((o.splitOn "TTY").length > 1) o
  check "pty_spawn: inherited env plus extra" ((o.splitOn "V=v1").length > 1) o
  -- cove_fd_write into the pty, cove_fd_read out of it
  fdWrite p.fd "hello\r".toUTF8
  let o2 ← readUntil p.fd (fun s => (s.splitOn "got:hello").length > 1)
  check "fd_write/fd_read: input reaches the program" ((o2.splitOn "got:hello").length > 1) o2
  -- cove_pty_wait: the exit code
  let code ← ptyWait p (block := true)
  check "pty_wait: exit code" (code == some 7) s!"{code}"
  -- reading after exit is end of file, not an error
  let rest ← readUntil p.fd (fun _ => false)
  check "fd_read: end of file after exit" true rest
  fdClose p.fd
  -- cove_pty_resize: the program sees the new size
  let q ← ptySpawn #["sh", "-c", "read x; stty size; sleep 0.2"] "" #[] 24 80
  ptyResize q.fd 40 120
  fdWrite q.fd "\r".toUTF8
  let o3 ← readUntil q.fd (fun s => (s.splitOn "40 120").length > 1)
  check "pty_resize: 40x120" ((o3.splitOn "40 120").length > 1) o3
  check "pty_wait: running is none, then exit 0" ((← ptyWait q) == none && (← ptyWait q (block := true)) == some 0)
  fdClose q.fd
  -- cove_term_raw / cove_term_restore / cove_term_size, on a pty's terminal
  let r ← ptySpawn #["sh", "-c", "read x; stty -a; read y; stty -a"] "" #[] 30 100
  check "term_size: 30x100" ((← termSize r.fd) == (30, 100))
  let saved ← termRaw r.fd
  fdWrite r.fd "\n".toUTF8   -- raw: no line editing, so a newline ends the read
  let o4 ← readUntil r.fd (fun s => (s.splitOn "icanon").length > 1)
  check "term_raw: icanon and echo off" ((o4.splitOn "-icanon").length > 1 && (o4.splitOn "-echo ").length > 1) o4
  termRestore r.fd saved
  fdWrite r.fd "\n".toUTF8
  let o5 ← readUntil r.fd (fun s => (s.splitOn "icanon").length > 2)
  let after := (o5.splitOn "icanon").getLast!
  let lastBlock := (o5.splitOn "speed").getLast!
  check "term_restore: icanon back on" ((lastBlock.splitOn "-icanon").length == 1 && (lastBlock.splitOn "icanon").length > 1) after
  let _ ← ptyWait r (block := true)
  fdClose r.fd
  -- cove_unix_listen / cove_unix_accept / cove_unix_connect
  let path := tmp ++ "/s.sock"
  let l ← unixListen path
  let mode ← IO.Process.output { cmd := "stat", args := if System.Platform.isOSX then #["-f", "%Lp", path] else #["-c", "%a", path] }
  check "unix_listen: mode 0600" (mode.stdout.trimAscii.toString == "600") mode.stdout
  let acc ← IO.asTask (prio := .dedicated) (unixAccept l)
  let c ← unixConnect path
  let (s, uid) ← IO.ofExcept acc.get
  check "unix_accept: peer uid is ours" (uid == (← getUid)) s!"{uid}"
  fdWrite c "ping".toUTF8
  let got ← fdRead s 16
  fdWrite s "pong".toUTF8
  let back ← fdRead c 16
  check "unix: bytes both ways" (got == "ping".toUTF8 && back == "pong".toUTF8)
  fdClose c
  check "unix: end of file when the peer closes" ((← fdRead s 16).isEmpty)
  fdClose s
  -- cove_fd_shutdown: wakes a reader blocked on the socket, and the descriptor stays ours.
  let acc2 ← IO.asTask (prio := .dedicated) (unixAccept l)
  let c2 ← unixConnect path
  let (s2, _) ← IO.ofExcept acc2.get
  let rd ← IO.asTask (prio := .dedicated) (fdRead s2 16)
  IO.sleep 200
  fdShutdown s2
  let mut woke := false
  for _ in [0:50] do
    if ← IO.hasFinished rd then woke := true; break
    IO.sleep 20
  check "fd_shutdown: a blocked reader wakes with end of file" (woke && (match rd.get with | .ok b => b.isEmpty | .error _ => false))
  check "fd_shutdown: again is not an error (the descriptor is still ours)" ((← (fdShutdown s2).toBaseIO) matches .ok _)
  fdClose s2; fdClose c2; fdClose l
  let noProg ← (ptySpawn #["/no/such/program"] "" #[] 24 80).toBaseIO
  check "pty_spawn: a missing program is an error" (match noProg with | .error _ => true | .ok _ => false)
  let bad ← (unixConnect (tmp ++ "/nope.sock")).toBaseIO
  check "unix_connect: an error, not a crash, with no listener" (match bad with | .error _ => true | .ok _ => false)
  IO.FS.removeDirAll tmp
  IO.println "linkshim: all checks passed"
  return 0
