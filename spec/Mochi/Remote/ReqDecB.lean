import Mochi.Remote.RespB
import Mochi.Remote.ReqB
import Mochi.Impl.Fast.CkptB

/-!
# The request read from a byte array (C27-S3)

The daemon decoded a request as `decodeReq b.toList`: on a Cove landing (1,271
files, 31 MB) the list of the request and the decoded `Input`'s files are each
about 750 MB. Here the request is decoded in place (`BCodec`'s index decoders,
`MDec` from `RespB.lean`), and an agent request's files are slices of the
request (`ByteArray.extract`), as `InputB`.

`decodeReqB_eq`: the decoded request, with the agent's input read as lists
(`ReqB.toReq`, `InputB.toInput`), is exactly `decodeReq` of the request's bytes.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.BCodec Mochi.Forge.Api

/-- A request with an agent's input as byte arrays. -/
inductive ReqB where
  | agent (cmd : ACmd) (inp : InputB)
  | other (r : Req)

def ReqB.toReq : ReqB → Req
  | .agent c i => .agent c i.toInput
  | .other r => r

open MDec

section
variable {arr : ByteArray}

private theorem finA {β α : Type} (g : β → α) (a : β) {r : Bytes} (hr : r <:+ arr.toList) :
    Agree arr ((pure (a, arr.size - r.length) : Option (β × Nat)).map fun p => (g p.1, p.2)) (pure (g a, r)) := by
  simpa using Agree.some hr

private theorem idM {α : Type} {c : Codec α} (B : BCodec c) {r : Bytes} (h : r <:+ arr.toList) :
    Agree arr ((B.dec arr (arr.size - r.length)).map fun p => (id p.1, p.2)) (c.dec r) := by
  simpa using B.dec_at h
end

/-- `C.acmd` in place. -/
def acmdM : MDec C.acmd ACmd id where
  dec arr i := do
    let (t, j) ← decNatB arr i
    match t with
    | 0 => do
      let (n, j) ← BCodec.string.dec arr j; let (x, j) ← (BCodec.option BCodec.nat).dec arr j
      let (b, j) ← BCodec.bool.dec arr j; pure (.wsNew n x b, j)
    | 1 => do let (n, j) ← BCodec.string.dec arr j; let (b, j) ← BCodec.bool.dec arr j; pure (.wsRm n b, j)
    | 2 => do
      let (ws, j) ← BCodec.string.dec arr j; let (ag, j) ← (BCodec.option BCodec.string).dec arr j
      let (it, j) ← BCodec.string.dec arr j; let (rd, j) ← (BCodec.list (BCodec.list BCodec.string)).dec arr j
      let (b, j) ← BCodec.bool.dec arr j; pure (.land ws ag it rd b, j)
    | 3 => do
      let (ids, j) ← (BCodec.list BCodec.string).dec arr j; let (ws, j) ← BCodec.string.dec arr j
      let (it, j) ← BCodec.string.dec arr j; let (rd, j) ← (BCodec.list (BCodec.list BCodec.string)).dec arr j
      let (b, j) ← BCodec.bool.dec arr j; pure (.resolve ids ws it rd b, j)
    | 4 => do let (b, j) ← BCodec.bool.dec arr j; pure (.conflicts b, j)
    | 5 => do let (b, j) ← BCodec.bool.dec arr j; pure (.obligations b, j)
    | 6 => do
      let (o, j) ← BCodec.string.dec arr j; let (ws, j) ← BCodec.string.dec arr j
      let (b, j) ← BCodec.bool.dec arr j; pure (.claim o ws b, j)
    | 7 => do
      let (o, j) ← BCodec.string.dec arr j; let (ws, j) ← BCodec.string.dec arr j
      let (b, j) ← BCodec.bool.dec arr j; pure (.release o ws b, j)
    | 8 => do let (ws, j) ← BCodec.string.dec arr j; let (b, j) ← BCodec.bool.dec arr j; pure (.refresh ws b, j)
    | 9 => do let (ws, j) ← BCodec.string.dec arr j; let (b, j) ← BCodec.bool.dec arr j; pure (.status ws b, j)
    | 10 => do let (n, j) ← BCodec.string.dec arr j; let (b, j) ← BCodec.bool.dec arr j; pure (.wsView n b, j)
    | _ => none
  ok arr r h := by
    refine map_bind_agree (BCodec.nat.dec_at h) fun t r1 hr1 => ?_
    have fin := fun (a : ACmd) r (hr : r <:+ arr.toList) => finA (arr := arr) id a hr
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
    · exact mbind (G := id) (idM _ hr1) fun n r2 hr2 => mbind (G := id) (idM (BCodec.option BCodec.nat) hr2)
        fun x r3 hr3 => mbind (G := id) (idM BCodec.bool hr3) fun b r4 hr4 => fin (.wsNew n x b) r4 hr4
    · exact mbind (G := id) (idM _ hr1) fun n r2 hr2 => mbind (G := id) (idM BCodec.bool hr2)
        fun b r3 hr3 => fin (.wsRm n b) r3 hr3
    · exact mbind (G := id) (idM _ hr1) fun ws r2 hr2 => mbind (G := id) (idM (BCodec.option BCodec.string) hr2)
        fun ag r3 hr3 => mbind (G := id) (idM BCodec.string hr3) fun it r4 hr4 =>
        mbind (G := id) (idM (BCodec.list (BCodec.list BCodec.string)) hr4) fun rd r5 hr5 =>
        mbind (G := id) (idM BCodec.bool hr5) fun b r6 hr6 => fin (.land ws ag it rd b) r6 hr6
    · exact mbind (G := id) (idM (BCodec.list BCodec.string) hr1) fun ids r2 hr2 =>
        mbind (G := id) (idM BCodec.string hr2) fun ws r3 hr3 =>
        mbind (G := id) (idM BCodec.string hr3) fun it r4 hr4 =>
        mbind (G := id) (idM (BCodec.list (BCodec.list BCodec.string)) hr4) fun rd r5 hr5 =>
        mbind (G := id) (idM BCodec.bool hr5) fun b r6 hr6 => fin (.resolve ids ws it rd b) r6 hr6
    · exact mbind (G := id) (idM BCodec.bool hr1) fun b r2 hr2 => fin (.conflicts b) r2 hr2
    · exact mbind (G := id) (idM BCodec.bool hr1) fun b r2 hr2 => fin (.obligations b) r2 hr2
    · exact mbind (G := id) (idM BCodec.string hr1) fun o r2 hr2 =>
        mbind (G := id) (idM BCodec.string hr2) fun ws r3 hr3 =>
        mbind (G := id) (idM BCodec.bool hr3) fun b r4 hr4 => fin (.claim o ws b) r4 hr4
    · exact mbind (G := id) (idM BCodec.string hr1) fun o r2 hr2 =>
        mbind (G := id) (idM BCodec.string hr2) fun ws r3 hr3 =>
        mbind (G := id) (idM BCodec.bool hr3) fun b r4 hr4 => fin (.release o ws b) r4 hr4
    · exact mbind (G := id) (idM BCodec.string hr1) fun ws r2 hr2 =>
        mbind (G := id) (idM BCodec.bool hr2) fun b r3 hr3 => fin (.refresh ws b) r3 hr3
    · exact mbind (G := id) (idM BCodec.string hr1) fun ws r2 hr2 =>
        mbind (G := id) (idM BCodec.bool hr2) fun b r3 hr3 => fin (.status ws b) r3 hr3
    -- C31-G7-head-view, tag 10
    · exact mbind (G := id) (idM _ hr1) fun n r2 hr2 => mbind (G := id) (idM BCodec.bool hr2)
        fun b r3 hr3 => fin (.wsView n b) r3 hr3
    · exact Agree.none

/-- `C.query` in place. -/
def queryM : MDec C.query Query id where
  dec arr i := do
    let (t, j) ← decNatB arr i
    match t with
    | 0 => pure (.changes, j)
    | 1 => pure (.files, j)
    | 2 => pure (.conflicts, j)
    | 3 => do let (p, j) ← BCodec.string.dec arr j; pure (.blame p, j)
    | 4 => pure (.bundle, j)
    | 5 => do let (d, j) ← BCodec.string.dec arr j; pure (.tree d, j)
    | 6 => do let (p, j) ← BCodec.string.dec arr j; pure (.history p, j)
    | 7 => do let (n, j) ← BCodec.nat.dec arr j; pure (.change n, j)
    | 8 => do let (n, j) ← BCodec.string.dec arr j; pure (.search n, j)
    | 9 => pure (.histories, j)
    | 10 => do let (p, j) ← BCodec.string.dec arr j; pure (.raw p, j)
    | 11 => pure (.raws, j)
    | _ => none
  ok arr r h := by
    refine map_bind_agree (BCodec.nat.dec_at h) fun t r1 hr1 => ?_
    have fin := fun (a : Query) r (hr : r <:+ arr.toList) => finA (arr := arr) id a hr
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
    · exact fin .changes r1 hr1
    · exact fin .files r1 hr1
    · exact fin .conflicts r1 hr1
    · exact mbind (G := id) (idM BCodec.string hr1) fun x r2 hr2 => fin (.blame x) r2 hr2
    · exact fin .bundle r1 hr1
    · exact mbind (G := id) (idM BCodec.string hr1) fun x r2 hr2 => fin (.tree x) r2 hr2
    · exact mbind (G := id) (idM BCodec.string hr1) fun x r2 hr2 => fin (.history x) r2 hr2
    · exact mbind (G := id) (idM BCodec.nat hr1) fun x r2 hr2 => fin (.change x) r2 hr2
    · exact mbind (G := id) (idM BCodec.string hr1) fun x r2 hr2 => fin (.search x) r2 hr2
    · exact fin .histories r1 hr1
    · exact mbind (G := id) (idM BCodec.string hr1) fun x r2 hr2 => fin (.raw x) r2 hr2
    · exact fin .raws r1 hr1
    · exact Agree.none

/-- `C.file` in place: the bytes a slice. -/
def fileM : MDec C.file (List String × ByteArray) (fun x => (x.1, x.2.toList)) where
  dec arr i := do
    let (p, j) ← (BCodec.list BCodec.string).dec arr i
    let (b, j) ← MDec.bytes.dec arr j
    pure ((p, b), j)
  ok arr r h := by
    exact mbind (G := id) (idM (BCodec.list BCodec.string) h) fun p r2 hr2 =>
      mbind (MDec.bytes.ok arr r2 hr2) fun b r3 hr3 =>
        finA (arr := arr) (fun x : List String × ByteArray => (x.1, x.2.toList)) (p, b) hr3

theorem toInput_eq (i : InputB) : i.toInput =
    { files := i.files.map (fun x => (x.1, x.2.toList)), base := i.base.toList, reads := i.reads.toList,
      pinned := i.pinned.toList, modes := i.modes, facts := i.facts.toList,
      wsFacts := i.wsFacts.toList, mark := i.mark,
      imports := i.imports.toList, now := i.now } := by
  simp [InputB.toInput, bl, BA.toList_data]

/-- `C.modeEntry` in place (C27-R-modes-land). -/
def modeEntryB : BCodec C.modeEntry := BCodec.prod (BCodec.list BCodec.string) Mochi.Impl.Fast.tkindB

/-- `C.input` in place: the files and byte fields slices. -/
def inputM : MDec C.input InputB InputB.toInput where
  dec arr i := do
    let (fs, j) ← (MDec.list fileM).dec arr i
    let (ba, j) ← MDec.bytes.dec arr j; let (rd, j) ← MDec.bytes.dec arr j
    let (pn, j) ← MDec.bytes.dec arr j
    let (md, j) ← (BCodec.option (BCodec.list modeEntryB)).dec arr j
    let (fa, j) ← MDec.bytes.dec arr j; let (wf, j) ← MDec.bytes.dec arr j
    let (mrk, j) ← BCodec.string.dec arr j; let (im, j) ← MDec.bytes.dec arr j; let (n, j) ← BCodec.nat.dec arr j
    pure ((⟨fs, ba, rd, pn, md, fa, wf, mrk, im, n⟩ : InputB), j)
  ok arr r h := by
    have Bt := fun r (h : r <:+ arr.toList) => MDec.bytes.ok arr r h
    exact mbind ((MDec.list fileM).ok arr r h) fun fs r2 hr2 =>
      mbind (Bt r2 hr2) fun ba r3 hr3 => mbind (Bt r3 hr3) fun rd r4 hr4 =>
      mbind (Bt r4 hr4) fun pn r5 hr5 =>
      mbind (G := id) (idM (BCodec.option (BCodec.list modeEntryB)) hr5) fun md r5' hr5' =>
      mbind (Bt r5' hr5') fun fa r6 hr6 =>
      mbind (Bt r6 hr6) fun wf r7 hr7 => mbind (G := id) (idM BCodec.string hr7) fun mrk r8 hr8 =>
      mbind (Bt r8 hr8) fun im r9 hr9 => mbind (G := id) (idM BCodec.nat hr9) fun n r10 hr10 => by
        have := finA (arr := arr) InputB.toInput ⟨fs, ba, rd, pn, md, fa, wf, mrk, im, n⟩ hr10
        rw [toInput_eq] at this
        simpa [C.input] using this

/-- `C.req` in place: an agent's input as byte arrays. -/
def reqM : MDec C.req ReqB ReqB.toReq where
  dec arr i := do
    let (t, j) ← decNatB arr i
    match t with
    | 0 => do let (c, j) ← acmdM.dec arr j; let (x, j) ← inputM.dec arr j; pure (.agent c x, j)
    | 1 => do
      let (n, j) ← BCodec.nat.dec arr j; let (h, j) ← BCodec.bytes.dec arr j; let (l, j) ← BCodec.bytes.dec arr j
      pure (.other (.pull n h l), j)
    | 2 => do let (q, j) ← queryM.dec arr j; pure (.other (.forge q), j)
    | 3 => do let (a, j) ← (BCodec.list BCodec.string).dec arr j; pure (.other (.search a), j)
    | _ => none
  ok arr r h := by
    refine map_bind_agree (BCodec.nat.dec_at h) fun t r1 hr1 => ?_
    have fin := fun (a : ReqB) r (hr : r <:+ arr.toList) => finA (arr := arr) ReqB.toReq a hr
    rcases t with _ | _ | _ | _ | t
    · exact mbind (acmdM.ok arr r1 hr1) fun c r2 hr2 =>
        mbind (inputM.ok arr r2 hr2) fun x r3 hr3 => fin (.agent c x) r3 hr3
    · exact mbind (G := id) (idM BCodec.nat hr1) fun n r2 hr2 =>
        mbind (G := id) (idM BCodec.bytes hr2) fun hb r3 hr3 =>
        mbind (G := id) (idM BCodec.bytes hr3) fun lb r4 hr4 => fin (.other (.pull n hb lb)) r4 hr4
    · exact mbind (queryM.ok arr r1 hr1) fun q r2 hr2 => fin (.other (.forge q)) r2 hr2
    · exact mbind (G := id) (idM (BCodec.list BCodec.string) hr1) fun a r2 hr2 => fin (.other (.search a)) r2 hr2
    · exact Agree.none

/-- `decodeReq` on a byte array: the version byte, then one request and nothing after it. -/
def decodeReqB (arr : ByteArray) : Option ReqB :=
  if h : 0 < arr.size then
    if arr[0] = version then
      match reqM.dec arr 1 with
      | some (r, j) => if j = arr.size then some r else none
      | none => none
    else none
  else none

/-- **The byte-array request is the request.** -/
theorem decodeReqB_eq (arr : ByteArray) :
    (decodeReqB arr).map ReqB.toReq = decodeReq arr.toList := by
  unfold decodeReqB
  by_cases h0 : 0 < arr.size
  · have hl : arr.toList = arr[0] :: arr.toList.drop 1 := by
      rw [← BA.drop_cons arr h0]; simp
    have hs : arr.toList.drop 1 <:+ arr.toList := BA.drop_suffix arr 1
    have hpos : arr.size - (arr.toList.drop 1).length = 1 := by simp; omega
    obtain ⟨h1, h2⟩ := reqM.ok arr _ hs
    rw [hpos] at h1
    simp only [h0, ↓reduceDIte]
    rw [hl]
    simp only [decodeReq]
    by_cases hv : arr[0] = version
    · simp only [hv, ↓reduceIte, Codec.decode]
      cases hd : reqM.dec arr 1 with
      | none =>
        rw [hd] at h1
        cases hc : C.req.dec (arr.toList.drop 1) with
        | none => simp
        | some p => rw [hc] at h1; simp at h1
      | some q =>
        obtain ⟨rb, j⟩ := q
        rw [hd] at h1
        cases hc : C.req.dec (arr.toList.drop 1) with
        | none => rw [hc] at h1; simp at h1
        | some p =>
          obtain ⟨a, rest⟩ := p
          rw [hc] at h1
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨ha, hj⟩ := h1
          have hle := (h2 _ hc).length_le
          simp only [BA.length_toList] at hle
          by_cases hr : rest = []
          · subst hr; simp at hj; simp [hj, ha]
          · have : j ≠ arr.size := by
              have : rest.length ≠ 0 := by simpa using hr
              omega
            simp only [this, ↓reduceIte, Option.map_none]
            cases rest with
            | nil => exact absurd rfl hr
            | cons _ _ => rfl
    · simp [hv]
  · have : arr.toList = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [BA.length_toList]; omega
    simp [h0, this, decodeReq]

end Mochi.Remote
