import Mochi.Forge.Fast
import Mochi.Impl.Fast.CkptB
import Mochi.Search.Cli

/-!
# Read side for WebAssembly (spike, `docs/wasm-spike.md`)

Build glue only: no logic of its own beyond composing proved functions, the
way `Main.forge` and `Main.run`'s `search` branch do. Listed in `docs/TCB.md`.

* `load` is `Main.forge`'s `make`: `loadCB` through the checkpoint without the
  objects, again with them if it asks (`loadCB_eq`: it is `loadC`).
* A session keeps the loaded state, `Thin.srcOfT st` and `ownerIx` of it, and answers
  each forge query as `serveSt` does (`answerIx`, `answerIx_eq`), without
  reloading. `serveSt` is a pure function of the state, so this is the same
  output as one `mochi forge` process per query (`serveC_eq`).
* `search` answers as `Search.run` does, with the index built once per
  session from the same loaded state.
* `ckpt` encodes the checkpoint `mochi` would write for the loaded state
  (`ckptActsB`), so a client can be handed the checkpoint instead of the
  objects file.

The C entry points (`mochi_w_*`) are in `c/mochi_wasm.c`; `main` is a
benchmark driver used for both the native and the wasm build.
-/

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Repo

namespace MochiWasm

structure Session where
  st : FState
  src : Src
  ix : Mochi.Forge.Fast.OwnerIx
  search : Option Mochi.Search.Index := none

/-- `Main.forge`'s load: through the checkpoint, with the objects only if asked. -/
def load (ck objs log : ByteArray) : Except String FState :=
  let l := log.toList
  match loadCB ck l none with
  | .ok st _ _ => .ok st
  | .err e => .error e
  | .needObjects => match loadCB ck l (some objs.toList) with
    | .ok st _ _ => .ok st
    | .err e => .error e
    | .needObjects => .error "objects needed twice"

def session (st : FState) : Session :=
  let src := Mochi.Forge.Thin.srcOfT st
  { st, src, ix := Mochi.Forge.Fast.ownerIx src }

/-- The checkpoint `mochi` writes for this state (`ckptActsB`). -/
def ckpt (st : FState) (objs log : ByteArray) : ByteArray :=
  match ckptActsB ckptEvery st objs.size log.size (lastFrameOf log.toList) with
  | [.writeHead b] => b
  | _ => .empty

def outBytes (acts : List Action) : ByteArray :=
  acts.foldl (fun b a => match a with
    | .out x => b ++ x.toByteArray
    | .err m => b ++ ("error: " ++ m).toUTF8
    | _ => b) .empty

/-- One query: `forge Q...` (JSON, as `GET /api/forge/...`) or `search Q...`
(text, as `mochi search`). -/
def query (s : Session) (args : List String) : Session × ByteArray :=
  match args with
  | "forge" :: q => match Mochi.Forge.Api.parseQuery q with
    | none => (s, Mochi.Forge.Api.usage.toUTF8)
    | some q =>
      (s, (Mochi.Forge.Wire.encode (Mochi.Forge.Fast.answerIx s.src s.ix q) ++ "\n").toUTF8)
  | "search" :: q => match Mochi.Search.parseQuery q with
    | none => (s, Mochi.Search.searchUsage.toUTF8)
    | some q =>
      let ix := s.search.getD (Mochi.Search.Index.build (Mochi.Search.fastSource s.st s.st.headView))
      ({ s with search := some ix }, outBytes (Mochi.Search.answer ix s.st q))
  | _ => (s, "usage: forge QUERY | search QUERY\n".toUTF8)

/-! ## The C/JS boundary: one global session -/

initialize stRef : IO.Ref (Option FState) ← IO.mkRef none
initialize sessRef : IO.Ref (Option Session) ← IO.mkRef none

/-- Load a store (the state only); `""` on success, else the error. -/
@[export mochi_w_load]
def wLoad (ck objs log : ByteArray) : IO String := do
  sessRef.set none
  match load ck objs log with
  | .ok st => stRef.set (some st); return ""
  | .error e => stRef.set none; return e

/-- Build the forge's view of the loaded store (`srcOfF`, `ownerIx`), once. -/
@[export mochi_w_index]
def wIndex : IO Bool := do
  if (← sessRef.get).isSome then return true
  let some st ← stRef.get | return false
  sessRef.set (some (session st))
  return true

/-- Answer a query given as tab-separated words. -/
@[export mochi_w_query]
def wQuery (q : String) : IO ByteArray := do
  unless ← wIndex do return "error: no store loaded\n".toUTF8
  let some s ← sessRef.get | return "error: no store loaded\n".toUTF8
  let (s', out) := query s (q.splitOn "\t")
  sessRef.set (some s')
  return out

/-- The checkpoint for the loaded store. -/
@[export mochi_w_ckpt]
def wCkpt (objs log : ByteArray) : IO ByteArray := do
  let some st ← stRef.get | return .empty
  return ckpt st objs log

/-- Drop the session. -/
@[export mochi_w_unload]
def wUnload : IO Unit := do sessRef.set none; stRef.set none

end MochiWasm

/-! ## Benchmark driver -/

@[extern "mochi_w_peak"] opaque peakBytes : IO UInt64
@[extern "mochi_w_cur"] opaque curBytes : IO UInt64

/-- Evaluate `a` here (the compiler may otherwise sink a pure `let` past the clock). -/
@[noinline] def force (a : α) : IO α := pure a

def readOr (p : System.FilePath) : IO ByteArray := do
  if ← p.pathExists then IO.FS.readBinFile p else return .empty

def ms (a b : Nat) : String :=
  let us := (b - a) / 1000
  s!"{us / 1000}.{(us % 1000) / 100}{(us % 100) / 10}"

def mb (x : UInt64) : String := s!"{x.toNat / 1048576}"

def mark (what : String) (t0 t1 : Nat) (extra : String := "") : IO Unit := do
  IO.println s!"{what}\t{ms t0 t1} ms\tpeak {mb (← peakBytes)} MB\tcur {mb (← curBytes)} MB{extra}"

/-- `mochiwasm DIR MODE [QUERY...]`: MODE is `full` (no checkpoint), `ck`
(a checkpoint file `DIR/.mochi/head`), `mkck` (write `DIR/head.ck`), or
`stages` (time the pieces of a full load). Each QUERY is tab-separated words;
its output goes to `DIR/out.N`. -/
def main (args : List String) : IO UInt32 := do
  let dir :: mode :: qs := args | IO.println "usage: mochiwasm DIR full|ck|mkck|stages [QUERY...]"; return 2
  let d : System.FilePath := dir / ".mochi"
  let t0 ← IO.monoNanosNow
  let objs ← readOr (d / "objects")
  let log ← readOr (d / "log")
  let ck ← if mode == "ck" || mode == "ckstages" then readOr (d / "head") else pure .empty
  let t1 ← IO.monoNanosNow
  mark s!"read {objs.size}+{log.size}+{ck.size} B" t0 t1
  -- `stagesF`: the same, with the pre-`Thin` source (`srcOfF`, every op's past built)
  if mode == "stages" || mode == "stagesF" then
    -- `FState.load`'s steps, one at a time (the same functions, in its order)
    let t0 ← IO.monoNanosNow
    let ol ← force objs.toList
    let ll ← force log.toList
    let t1 ← IO.monoNanosNow
    mark s!"toList ({ol.length + ll.length} cells)" t0 t1
    let (frs, _) ← force (readFrames ol)
    let t2 ← IO.monoNanosNow
    mark s!"readFrames ({frs.length} objects, {(frs.map List.length).sum} B)" t1 t2
    let some os ← force (frs.foldlM (fun s b => (FObjs.put b s).map (·.2)) ({} : FObjs)) | return 1
    let t3 ← IO.monoNanosNow
    mark "FObjs.put (sha256 of each)" t2 t3
    let (some rs, _) ← force (readRecords Codec.bytes ll) | return 1
    let mut st : FState := { (default : FState) with objs := os }
    let mut t := (← IO.monoNanosNow)
    for r in rs do
      match r with
      | .submit h =>
        let some o ← force (st.objs.getObj cobjC h) | return 1
        let t' ← IO.monoNanosNow
        mark s!"  decode change {o.id} ({o.edits.length} edits)" t t'
        let some s' ← force (st.submit o) | return 1
        st := { s' with log := st.log ++ [r] }
        let t'' ← IO.monoNanosNow
        mark s!"  submit {o.id}" t' t''
        t := t''
      | .land c =>
        let some s' ← force (st.land c) | return 1
        st := { s' with log := st.log ++ [r] }
        let t' ← IO.monoNanosNow
        mark s!"  land {c}" t t'
        t := t'
    -- the size of the expanded changes' `past` lists (each edit lists every
    -- earlier op at its key: the base's ids and the change's earlier edits)
    let mut pastCells := 0
    let mut maxKey := 0
    for c in st.storeOrder do
      let some o := st.changes[c]? | continue
      let cnt : Std.HashMap (List String) Nat := o.edits.foldl (fun m e => m.insert e.key (m.getD e.key 0 + 1)) {}
      for (k, n) in cnt.toList do
        pastCells := pastCells + n * (st.base c k).length + n * (n - 1) / 2
        maxKey := max maxKey n
    IO.println s!"expanded `past` lists: {pastCells} cells (largest key: {maxKey} edits in one change)"
    let t4 ← IO.monoNanosNow
    let src ← force (if mode == "stagesF" then Mochi.Impl.Agent.srcOfF st else Mochi.Forge.Thin.srcOfT st)
    let n ← force src.store.length
    let t5 ← IO.monoNanosNow
    mark s!"{if mode == "stagesF" then "srcOfF" else "srcOfT"} ({n} changes)" t4 t5
    let ix ← force (Mochi.Forge.Fast.ownerIx src)
    let k ← force ix.size
    let t6 ← IO.monoNanosNow
    mark s!"ownerIx ({k} lines)" t5 t6
    let out ← force (Mochi.Forge.Wire.encode (Mochi.Forge.Fast.answerIx src ix .bundle))
    let t7 ← IO.monoNanosNow
    mark s!"bundle answer+encode ({out.utf8ByteSize} B)" t6 t7
    return 0
  if mode == "ckstages" then
    let t0 ← IO.monoNanosNow
    let some k ← force (readCkptB ck) | IO.println "no ckpt"; return 1
    let t1 ← IO.monoNanosNow
    mark s!"readCkptB ({k.changes.length} changes, {k.texts.length} texts)" t0 t1
    let some st ← force k.toState | return 1
    let t2 ← IO.monoNanosNow
    mark "Ckpt.toState" t1 t2
    let src ← force (Mochi.Forge.Thin.srcOfT st)
    let n ← force src.store.length
    let t3 ← IO.monoNanosNow
    mark s!"srcOfT ({n} changes)" t2 t3
    let ix ← force (Mochi.Forge.Fast.ownerIx src)
    let k ← force ix.size
    let t4 ← IO.monoNanosNow
    mark s!"ownerIx ({k} lines)" t3 t4
    return 0
  let r ← (MochiWasm.wLoad ck objs log)
  let t2 ← IO.monoNanosNow
  unless r.isEmpty do IO.println s!"load error: {r}"; return 1
  mark "load" t1 t2
  if mode == "ck" || mode == "full" then
    discard <| MochiWasm.wIndex
    let t3 ← IO.monoNanosNow
    mark "index (srcOfT, ownerIx)" t2 t3
  if mode == "mkck" then
    let b ← MochiWasm.wCkpt objs log
    IO.FS.writeBinFile (dir / "head.ck") b
    let t3 ← IO.monoNanosNow
    mark s!"ckpt {b.size} B" t2 t3
    return 0
  let mut i := 0
  for q in qs do
    let t ← IO.monoNanosNow
    let out ← MochiWasm.wQuery q
    let t' ← IO.monoNanosNow
    IO.FS.writeBinFile (dir / s!"out.{i}") out
    mark s!"q {q.replace "\t" " "}" t t' s!"\t{out.size} B"
    i := i + 1
  return 0
