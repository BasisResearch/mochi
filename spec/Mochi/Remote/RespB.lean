import Mochi.Remote.Upgrade
import Mochi.Impl.BCodec

/-!
# The reply read from a byte array (C31-G5, step 2)

The client decoded a reply as `decodeResp b.toList`: on a Cove `workspace new` (34 MB of
files in the reply) that list peaked near 2 GB. Here the reply is decoded in place
(`BCodec`'s index decoders), and each payload (`out`, `write`, `append`, `appendAfter`) is
a slice of the reply (`ByteArray.extract`), so the client writes files from the bytes it
received.

`MDec c f`: a decoder at an index whose results, mapped by `f`, agree with the list codec
`c` on every suffix (`BCodec.Agree`). `decodeRespB_eq`: the decoded reply, with each slice
read as a list (`RespB.toResp`), is exactly `decodeResp` of the reply's bytes.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.BCodec

/-- `Action` with its byte payloads as byte arrays. -/
inductive ActionB where
  | out (b : ByteArray)
  | err (msg : String)
  | mkdir (dir : String)
  | append (file : String) (b : ByteArray)
  | write (file : String) (b : ByteArray)
  | appendAfter (file : String) (b : ByteArray)
  | rmtree (dir : String)
  | exit (code : Nat)

def ActionB.toAction : ActionB → Action
  | .out b => .out b.toList
  | .err m => .err m
  | .mkdir d => .mkdir d
  | .append f b => .append f b.toList
  | .write f b => .write f b.toList
  | .appendAfter f b => .appendAfter f b.toList
  | .rmtree d => .rmtree d
  | .exit n => .exit n

inductive RespB where
  | acts (msgs : List ActionB)
  | store (objs log : ByteArray)
  | fail (msg : String)

def RespB.toResp : RespB → Resp
  | .acts ms => .acts (ms.map ActionB.toAction)
  | .store o l => .store o.toList l.toList
  | .fail m => .fail m

/-- A decoder at an index whose results, mapped by `f`, agree with `c`. -/
structure MDec {α : Type} (c : Codec α) (β : Type) (f : β → α) where
  dec : ByteArray → Nat → Option (β × Nat)
  ok : ∀ arr r, r <:+ arr.toList →
    Agree arr ((dec arr (arr.size - r.length)).map fun p => (f p.1, p.2)) (c.dec r)

namespace MDec

variable {α β γ : Type} {c : Codec α} {f : β → α}

theorem map_bind_agree {arr : ByteArray} {x : Option (γ × Nat)} {y : Option (γ × Bytes)}
    {g : γ × Nat → Option (β × Nat)} {h : γ × Bytes → Option (α × Bytes)} {F : β × Nat → α × Nat}
    (hx : Agree arr x y)
    (hg : ∀ a r, r <:+ arr.toList → Agree arr ((g (a, arr.size - r.length)).map F) (h (a, r))) :
    Agree arr ((x >>= g).map F) (y >>= h) := by
  have : (x >>= g).map F = x >>= fun p => (g p).map F := by cases x <;> rfl
  rw [this]; exact Agree.bind hx hg

/-- A list decoder (`BCodec`'s), mapped by the identity. -/
def ofB (B : BCodec c) : MDec c α id where
  dec := B.dec
  ok arr r h := by simpa using B.dec_at h

/-- Byte strings as slices of the array. -/
def bytes : MDec Codec.bytes ByteArray ByteArray.toList where
  dec arr i := do
    let (n, j) ← decNatB arr i
    if j + n ≤ arr.size then some (arr.extract j (j + n), j + n) else none
  ok arr r h := by
    have hB := BCodec.bytes.dec_at h
    have heq : ∀ i, ((do
        let (n, j) ← decNatB arr i
        if j + n ≤ arr.size then some (arr.extract j (j + n), j + n) else none :
          Option (ByteArray × Nat)).map fun p => (p.1.toList, p.2)) = BCodec.bytes.dec arr i := by
      intro i
      simp only [BCodec.bytes]
      cases decNatB arr i with
      | none => rfl
      | some p =>
        obtain ⟨n, j⟩ := p
        simp only [Option.bind_eq_bind, Option.bind_some]
        by_cases hn : j + n ≤ arr.size
        · simp only [hn, ↓reduceIte, Option.map_some, BA.toList_extract]
          rw [sliceList_eq arr j (j + n) [] (by omega) hn, List.append_nil]
        · simp [hn]
    rw [heq]; exact hB

/-- `n` values, accumulated in an array. -/
def decN (M : MDec c β f) (arr : ByteArray) : Nat → Nat → Array β → Option (List β × Nat)
  | 0, i, acc => some (acc.toList, i)
  | n + 1, i, acc => match M.dec arr i with
    | none => none
    | some (a, j) => decN M arr n j (acc.push a)

theorem decN_ok (M : MDec c β f) (arr : ByteArray) :
    ∀ n r (acc : Array β), r <:+ arr.toList →
      Agree arr ((decN M arr n (arr.size - r.length) acc).map fun p => (p.1.map f, p.2))
        ((Codec.decN c n r).map fun (p : List α × Bytes) => ((acc.toList.map f) ++ p.1, p.2))
  | 0, r, acc, h => by simp [decN, Codec.decN]; exact Agree.some h
  | n + 1, r, acc, h => by
    obtain ⟨h1, h2⟩ := M.ok arr r h
    simp only [decN, Codec.decN]
    cases hd : M.dec arr (arr.size - r.length) with
    | none =>
      rw [hd] at h1
      cases hc : c.dec r with
      | none => simp; exact Agree.none
      | some p => rw [hc] at h1; simp at h1
    | some q =>
      obtain ⟨b, j⟩ := q
      rw [hd] at h1
      cases hc : c.dec r with
      | none => rw [hc] at h1; simp at h1
      | some p =>
        obtain ⟨a, r1⟩ := p
        rw [hc] at h1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨hfa, hj⟩ := h1
        have := decN_ok M arr n r1 (acc.push b) (h2 _ hc)
        rw [hj]
        simp only [Option.bind_eq_bind, Option.bind_some]
        revert this
        cases Codec.decN c n r1 <;> simp [pure, hfa]

def list (M : MDec c β f) : MDec (Codec.list c) (List β) (List.map f) where
  dec arr i := do
    let (n, j) ← decNatB arr i
    decN M arr n j #[]
  ok arr r h := by
    refine map_bind_agree (BCodec.nat.dec_at h) fun n r' hr => ?_
    simpa using decN_ok M arr n r' #[] hr

/-- Bind through a mapped agreement: the continuation sees the array-side value `b`,
the list side sees `G b`. -/
theorem mbind {δ ε : Type} {arr : ByteArray} {x : Option (δ × Nat)} {G : δ → γ} {y : Option (γ × Bytes)}
    {g : δ × Nat → Option (ε × Nat)} {h : γ × Bytes → Option (α × Bytes)} {F : ε × Nat → α × Nat}
    (hx : Agree arr (x.map fun p => (G p.1, p.2)) y)
    (hg : ∀ b r, r <:+ arr.toList → Agree arr ((g (b, arr.size - r.length)).map F) (h (G b, r))) :
    Agree arr ((x >>= g).map F) (y >>= h) := by
  obtain ⟨h1, h2⟩ := hx
  cases x with
  | none =>
    cases y with
    | none => exact Agree.none
    | some q => simp at h1
  | some p =>
    obtain ⟨b, j⟩ := p
    cases y with
    | none => simp at h1
    | some q =>
      obtain ⟨a, r⟩ := q
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨ha, hj⟩ := h1
      subst ha; subst hj
      exact hg b r (h2 _ rfl)

end MDec

open MDec in
/-- `C.action`, payloads as slices. -/
def actionM : MDec C.action ActionB ActionB.toAction where
  dec arr i := do
    let (t, j) ← decNatB arr i
    match t with
    | 0 => do let (x, j) ← MDec.bytes.dec arr j; pure (.out x, j)
    | 1 => do let (m, j) ← BCodec.string.dec arr j; pure (.err m, j)
    | 2 => do let (d, j) ← BCodec.string.dec arr j; pure (.mkdir d, j)
    | 3 => do let (f, j) ← BCodec.string.dec arr j; let (x, j) ← MDec.bytes.dec arr j; pure (.append f x, j)
    | 4 => do let (f, j) ← BCodec.string.dec arr j; let (x, j) ← MDec.bytes.dec arr j; pure (.write f x, j)
    | 5 => do let (f, j) ← BCodec.string.dec arr j; let (x, j) ← MDec.bytes.dec arr j; pure (.appendAfter f x, j)
    | 6 => do let (d, j) ← BCodec.string.dec arr j; pure (.rmtree d, j)
    | 7 => do let (n, j) ← BCodec.nat.dec arr j; pure (.exit n, j)
    | _ => none
  ok arr r h := by
    refine map_bind_agree (BCodec.nat.dec_at h) fun t r1 hr1 => ?_
    have S := fun r (h : r <:+ arr.toList) => (MDec.ofB BCodec.string).ok arr r h
    have N := fun r (h : r <:+ arr.toList) => (MDec.ofB BCodec.nat).ok arr r h
    have Bt := fun r (h : r <:+ arr.toList) => MDec.bytes.ok arr r h
    simp only [MDec.ofB, Prod.map, id] at S N
    have fin : ∀ (a : ActionB) r, r <:+ arr.toList →
        Agree arr ((pure (a, arr.size - r.length) : Option (ActionB × Nat)).map fun p => (p.1.toAction, p.2))
          (pure (a.toAction, r)) := fun a r hr => by simpa using Agree.some hr
    simp only [C.action]
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | t
    · exact mbind (Bt r1 hr1) fun b r2 hr2 => fin (.out b) r2 hr2
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 => fin (.err m) r2 hr2
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 => fin (.mkdir m) r2 hr2
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 =>
        mbind (Bt r2 hr2) fun b r3 hr3 => fin (.append m b) r3 hr3
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 =>
        mbind (Bt r2 hr2) fun b r3 hr3 => fin (.write m b) r3 hr3
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 =>
        mbind (Bt r2 hr2) fun b r3 hr3 => fin (.appendAfter m b) r3 hr3
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 => fin (.rmtree m) r2 hr2
    · exact mbind (G := id) (by simpa using N r1 hr1) fun m r2 hr2 => fin (.exit m) r2 hr2
    · exact Agree.none

open MDec in
/-- `C.resp`, payloads as slices. -/
def respM : MDec C.resp RespB RespB.toResp where
  dec arr i := do
    let (t, j) ← decNatB arr i
    match t with
    | 0 => do let (ms, j) ← (MDec.list actionM).dec arr j; pure (.acts ms, j)
    | 1 => do let (o, j) ← MDec.bytes.dec arr j; let (l, j) ← MDec.bytes.dec arr j; pure (.store o l, j)
    | 2 => do let (m, j) ← BCodec.string.dec arr j; pure (.fail m, j)
    | _ => none
  ok arr r h := by
    refine map_bind_agree (BCodec.nat.dec_at h) fun t r1 hr1 => ?_
    have S := fun r (h : r <:+ arr.toList) => (MDec.ofB BCodec.string).ok arr r h
    simp only [MDec.ofB, Prod.map, id] at S
    have fin : ∀ (a : RespB) r, r <:+ arr.toList →
        Agree arr ((pure (a, arr.size - r.length) : Option (RespB × Nat)).map fun p => (p.1.toResp, p.2))
          (pure (a.toResp, r)) := fun a r hr => by simpa using Agree.some hr
    simp only [C.resp]
    rcases t with _ | _ | _ | t
    · exact mbind ((MDec.list actionM).ok arr r1 hr1) fun ms r2 hr2 => fin (.acts ms) r2 hr2
    · exact mbind (MDec.bytes.ok arr r1 hr1) fun o r2 hr2 =>
        mbind (MDec.bytes.ok arr r2 hr2) fun l r3 hr3 => fin (.store o l) r3 hr3
    · exact mbind (G := id) (by simpa using S r1 hr1) fun m r2 hr2 => fin (.fail m) r2 hr2
    · exact Agree.none

/-- `decodeResp` on a byte array: the version byte, then one reply and nothing after it. -/
def decodeRespB (arr : ByteArray) : Option RespB :=
  if h : 0 < arr.size then
    if arr[0] = version then
      match respM.dec arr 1 with
      | some (r, j) => if j = arr.size then some r else none
      | none => none
    else none
  else none

/-- **The byte-array reply is the reply.** -/
theorem decodeRespB_eq (arr : ByteArray) :
    (decodeRespB arr).map RespB.toResp = decodeResp arr.toList := by
  unfold decodeRespB
  by_cases h0 : 0 < arr.size
  · have hl : arr.toList = arr[0] :: arr.toList.drop 1 := by
      rw [← BA.drop_cons arr h0]; simp
    have hs : arr.toList.drop 1 <:+ arr.toList := BA.drop_suffix arr 1
    have hpos : arr.size - (arr.toList.drop 1).length = 1 := by simp; omega
    obtain ⟨h1, h2⟩ := respM.ok arr _ hs
    rw [hpos] at h1
    simp only [h0, ↓reduceDIte]
    rw [hl]
    simp only [decodeResp]
    by_cases hv : arr[0] = version
    · simp only [hv, ↓reduceIte, Codec.decode]
      cases hd : respM.dec arr 1 with
      | none =>
        rw [hd] at h1
        cases hc : C.resp.dec (arr.toList.drop 1) with
        | none => simp
        | some p => rw [hc] at h1; simp at h1
      | some q =>
        obtain ⟨rb, j⟩ := q
        rw [hd] at h1
        cases hc : C.resp.dec (arr.toList.drop 1) with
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
    simp [h0, this, decodeResp]

/-! ## What the client does with a reply, on byte arrays -/

/-- `exitOf` (`exitOfB_eq`). -/
def exitOfB (ms : List ActionB) : Option Nat :=
  ms.foldl (fun r a => match a with | .exit n => some n | _ => r) none

theorem exitOfB_eq (ms : List ActionB) : exitOfB ms = exitOf (ms.map ActionB.toAction) := by
  unfold exitOfB exitOf; rw [List.foldl_map]; congr 1; funext r a; cases a <;> rfl

/-- `clientOk` (`clientOkB_eq`). -/
def clientOkB (cmd : ACmd) (ms : List ActionB) : Bool :=
  ms.all fun a => match a, cmd.dir? with
    | .out _, _ | .err _, _ | .exit _, _ => true
    | .mkdir d, some dir | .rmtree d, some dir | .write d _, some dir =>
      !(splitPath dir).contains ".." && underOk dir d
    | _, _ => false

theorem clientOkB_eq (cmd : ACmd) (ms : List ActionB) :
    clientOkB cmd ms = clientOk cmd (ms.map ActionB.toAction) := by
  unfold clientOkB clientOk; rw [List.all_map]; congr 1; funext a
  cases a <;> cases cmd.dir? <;> rfl

/-- `clientActs` (`clientActsB_eq`). -/
def clientActsB (cmd : ACmd) : Option RespB → List ActionB
  | some (.acts msgs) =>
    if clientOkB cmd msgs then msgs
    else [.err "refusing the remote's reply: it writes outside the workspace\n", .exit exitFailed]
  | some (.fail m) => [.err m, .exit exitFailed]
  | some (.store ..) => [.err "unexpected reply from the remote\n", .exit exitFailed]
  | none => [.err "malformed reply from the remote (is it the same protocol version?)\n", .exit exitFailed]

theorem clientActsB_eq (cmd : ACmd) (r : Option RespB) :
    (clientActsB cmd r).map ActionB.toAction = clientActs cmd (r.map RespB.toResp) := by
  rcases r with _ | ⟨ms⟩ | ⟨o, l⟩ | ⟨m⟩ <;> simp [clientActsB, clientActs, RespB.toResp, ActionB.toAction]
  by_cases h : clientOkB cmd ms
  · simp [h, ← clientOkB_eq]
  · simp [h, ← clientOkB_eq, ActionB.toAction]

/-- `versionError` (`versionErrorB_eq`): only the first byte. -/
def versionErrorB (arr : ByteArray) : Option String :=
  if h : 0 < arr.size then
    if arr[0] = version then none else some (mismatchMsg version.toNat arr[0].toNat)
  else none

theorem toList_cons (arr : ByteArray) (h : 0 < arr.size) : arr.toList = arr[0] :: arr.toList.drop 1 := by
  rw [← BA.drop_cons arr h]; simp

theorem toList_nil (arr : ByteArray) (h : ¬ 0 < arr.size) : arr.toList = [] := by
  apply List.eq_nil_of_length_eq_zero; rw [BA.length_toList]; omega

theorem versionErrorB_eq (arr : ByteArray) : versionErrorB arr = versionError arr.toList := by
  unfold versionErrorB
  by_cases h : 0 < arr.size
  · rw [toList_cons arr h]; simp [h, versionError]
  · rw [toList_nil arr h]; simp [h, versionError]

/-- `upgradeNeeded` (`upgradeNeededB_eq`). -/
def upgradeNeededB (arr : ByteArray) : Bool :=
  if h : 0 < arr.size then
    if arr[0] = version then
      match decodeRespB arr with
      | some (.fail m) => isUpgradeMsg version.toNat m
      | _ => false
    else decide (version < arr[0])
  else false

theorem upgradeNeededB_eq (arr : ByteArray) : upgradeNeededB arr = upgradeNeeded arr.toList := by
  have hd := decodeRespB_eq arr
  unfold upgradeNeededB
  by_cases h : 0 < arr.size
  · rw [toList_cons arr h] at hd ⊢
    simp only [h, ↓reduceDIte, upgradeNeeded]
    by_cases hv : arr[0] = version
    · simp only [hv, ↓reduceIte] at hd ⊢
      simp only [decodeResp, ↓reduceIte] at hd
      rw [← hd]
      rcases decodeRespB arr with _ | (_ | _ | _) <;> rfl
    · simp [hv]
  · rw [toList_nil arr h]; simp [h, upgradeNeeded]

end Mochi.Remote
