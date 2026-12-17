import Mochi.Impl.Fast.Ckpt
import Mochi.Impl.BCodec
import Mochi.Impl.BCodecF

/-!
# The checkpoint over `ByteArray`

The checkpoint file is ~200 KB for a 6,000-line file; encoding and decoding it
as `List UInt8` (and framing it: length, `take`, checksum) dominated a load.
Here the same codec and framing work on `ByteArray`, and are proved equal to
the list ones:

* `ckptB : BCodec ckptC` (`BCodec.lean`: agrees with `ckptC` on every input);
* `frameB_eq`: `frameB p` is `frame p.toList`;
* `readCkptB_eq`: `readCkptB b` is `readCkpt b.toList`, on every input;
* `runCB_eq`: `runCB` is `runC` with the checkpoint read and written as a
  `ByteArray` (the log, objects and files are as in `runC`).
-/

namespace Mochi.Impl.Fast

open Codec Cli Mochi.Impl.TreeK Mochi.Impl.LinesS

/-! ## Codecs of ops and changes -/

/-- Shape of every tag-dispatching decoder: no byte, or a byte `x` at `i`. -/
theorem tag_ok {α : Type} {arr : ByteArray} {r : Bytes} (h : r <:+ arr.toList)
    {f : (x : UInt8) → Nat → Option (α × Nat)} {g : Bytes → Option (α × Bytes)} (hg : g [] = none)
    (hfg : ∀ x r, x :: r <:+ arr.toList → r <:+ arr.toList →
      Agree arr (f x (arr.size - r.length)) (g (x :: r))) :
    Agree arr (if h : arr.size - r.length < arr.size then f arr[arr.size - r.length] (arr.size - r.length + 1)
      else none) (g r) := by
  cases r with
  | nil => simp [hg]; exact Agree.none
  | cons x r =>
    obtain ⟨hi, hx, hp, hr⟩ := BA.cons_pos h
    simp only [hi, ↓reduceDIte, hx]
    rw [← hp]
    exact hfg x r h hr

/-- `anchorB`'s decoder after the tag byte `x`; `j` is the index after it. -/
def anchorTag (arr : ByteArray) (x : UInt8) (j : Nat) : Option (Lines.Anchor × Nat) :=
    if x = 0 then some (.start, j)
    else if x = 1 then (BCodec.decNatB arr j).map fun (n, j) => (.atom n, j)
    else if x = 2 then some (.stop, j)
    else none

def anchorB : BCodec anchorC where
  enc a buf := match a with
    | .start => buf.push 0
    | .atom n => BCodec.encNatB n (buf.push 1)
    | .stop => buf.push 2
  dec arr i := if h : i < arr.size then anchorTag arr arr[i] (i + 1) else none
  enc_ok a buf := by cases a <;> simp [anchorC, BCodec.encNatB_ok]
  dec_ok arr := BCodec.dec_ok_of_suffix fun r h => tag_ok h rfl fun x r _ hr => by
    by_cases h0 : x = 0
    · subst h0; simp [anchorTag, anchorC]; exact Agree.some hr
    by_cases h1 : x = 1
    · subst h1; simp [anchorTag, anchorC]
      exact Agree.map (BCodec.decNatB_ok arr r hr) fun _ _ hr' => Agree.some hr'
    by_cases h2 : x = 2
    · subst h2; simp [anchorTag, anchorC]; exact Agree.some hr
    simp [anchorTag, anchorC, h0, h1, h2]; exact Agree.none

/-- `lrawB`'s decoder after the tag byte `x`; `j` is the index after it. -/
def lrawTag (arr : ByteArray) (x : UInt8) (j : Nat) : Option (Lines.Raw × Nat) :=
    if x = 0 then do
      let (u, j) ← anchorB.dec arr j
      let (v, k) ← anchorB.dec arr j
      pure (.ins u v, k)
    else if x = 1 then (BCodec.decNatB arr j).map fun (n, j) => (.del n, j)
    else none

def lrawB : BCodec lrawC where
  enc a buf := match a with
    | .ins u v => anchorB.enc v (anchorB.enc u (buf.push 0))
    | .del x => BCodec.encNatB x (buf.push 1)
  dec arr i := if h : i < arr.size then lrawTag arr arr[i] (i + 1) else none
  enc_ok a buf := by cases a <;> simp [lrawC, anchorB.enc_ok, BCodec.encNatB_ok]
  dec_ok arr := BCodec.dec_ok_of_suffix fun r h => tag_ok h rfl fun x r _ hr => by
    by_cases h0 : x = 0
    · subst h0; simp only [lrawTag, ↓reduceIte]
      exact Agree.bind (anchorB.dec_at hr) fun _ _ hr => Agree.bind (anchorB.dec_at hr) fun _ _ hr =>
        Agree.pure hr
    by_cases h1 : x = 1
    · subst h1; simp [lrawTag, lrawC]
      exact Agree.map (BCodec.decNatB_ok arr r hr) fun _ _ hr' => Agree.some hr'
    simp [lrawTag, lrawC, h0, h1]; exact Agree.none

/-- `parentB`'s decoder after the tag byte `x`; `j` is the index after it. -/
def parentTag (arr : ByteArray) (x : UInt8) (j : Nat) : Option (Tree.Parent × Nat) :=
    if x = 0 then some (.root, j)
    else if x = 1 then (BCodec.decNatB arr j).map fun (n, j) => (.inode n, j)
    else none

def parentB : BCodec parentC where
  enc a buf := match a with
    | .root => buf.push 0
    | .inode d => BCodec.encNatB d (buf.push 1)
  dec arr i := if h : i < arr.size then parentTag arr arr[i] (i + 1) else none
  enc_ok a buf := by cases a <;> simp [parentC, BCodec.encNatB_ok]
  dec_ok arr := BCodec.dec_ok_of_suffix fun r h => tag_ok h rfl fun x r _ hr => by
    by_cases h0 : x = 0
    · subst h0; simp [parentTag, parentC]; exact Agree.some hr
    by_cases h1 : x = 1
    · subst h1; simp [parentTag, parentC]
      exact Agree.map (BCodec.decNatB_ok arr r hr) fun _ _ hr' => Agree.some hr'
    simp [parentTag, parentC, h0, h1]; exact Agree.none

/-- `tkindB`'s decoder after the tag byte `x` (C27-R-modes: four kinds, the old two keeping
the bytes `bool` wrote for them). -/
def tkindTag (x : UInt8) (j : Nat) : Option (Tree.Kind × Nat) :=
  if x = 0 then some (.file, j)
  else if x = 1 then some (.dir, j)
  else if x = 2 then some (.exe, j)
  else if x = 3 then some (.link, j)
  else none

def tkindB : BCodec tkindC where
  enc a buf := match a with
    | .file => buf.push 0
    | .dir => buf.push 1
    | .exe => buf.push 2
    | .link => buf.push 3
  dec arr i := if h : i < arr.size then tkindTag arr[i] (i + 1) else none
  enc_ok a buf := by cases a <;> simp [tkindC]
  dec_ok arr := BCodec.dec_ok_of_suffix fun r h => tag_ok h rfl fun x r _ hr => by
    by_cases h0 : x = 0
    · subst h0; simp [tkindTag, tkindC]; exact Agree.some hr
    by_cases h1 : x = 1
    · subst h1; simp [tkindTag, tkindC]; exact Agree.some hr
    by_cases h2 : x = 2
    · subst h2; simp [tkindTag, tkindC]; exact Agree.some hr
    by_cases h3 : x = 3
    · subst h3; simp [tkindTag, tkindC]; exact Agree.some hr
    simp [tkindTag, tkindC, h0, h1, h2, h3]; exact Agree.none

/-- `trawB`'s decoder after the tag byte `x`; `j` is the index after it. -/
def trawTag (arr : ByteArray) (x : UInt8) (j : Nat) : Option (Tree.Raw × Nat) :=
    if x = 0 then do
      let (p, j) ← parentB.dec arr j
      let (n, j) ← BCodec.string.dec arr j
      let (k, j) ← tkindB.dec arr j
      pure (.mk p n k, j)
    else if x = 1 then do
      let (f, j) ← BCodec.decNatB arr j
      let (p, j) ← parentB.dec arr j
      let (n, j) ← BCodec.string.dec arr j
      pure (.mv f p n, j)
    else if x = 2 then (BCodec.decNatB arr j).map fun (n, j) => (.rm n, j)
    else if x = 3 then do
      let (f, j) ← BCodec.decNatB arr j
      let (p, j) ← parentB.dec arr j
      let (n, j) ← BCodec.string.dec arr j
      let (k, j) ← tkindB.dec arr j
      pure (.chmod f p n k, j)
    else none

def trawB : BCodec trawC where
  enc a buf := match a with
    | .mk p n k => tkindB.enc k (BCodec.string.enc n (parentB.enc p (buf.push 0)))
    | .mv f p n => BCodec.string.enc n (parentB.enc p (BCodec.encNatB f (buf.push 1)))
    | .rm f => BCodec.encNatB f (buf.push 2)
    | .chmod f p n k =>
      tkindB.enc k (BCodec.string.enc n (parentB.enc p (BCodec.encNatB f (buf.push 3))))
  dec arr i := if h : i < arr.size then trawTag arr arr[i] (i + 1) else none
  enc_ok a buf := by
    cases a <;> simp [trawC, parentB.enc_ok, BCodec.string.enc_ok, tkindB.enc_ok, BCodec.encNatB_ok,
      List.append_assoc]
  dec_ok arr := BCodec.dec_ok_of_suffix fun r h => tag_ok h rfl fun x r _ hr => by
    by_cases h0 : x = 0
    · subst h0; simp only [trawTag, ↓reduceIte]
      exact Agree.bind (parentB.dec_at hr) fun _ _ hr => Agree.bind (BCodec.string.dec_at hr) fun _ _ hr =>
        Agree.bind (tkindB.dec_at hr) fun _ _ hr => Agree.pure hr
    by_cases h1 : x = 1
    · subst h1; simp only [trawTag, ↓reduceIte]
      exact Agree.bind (BCodec.nat.dec_at hr) fun _ _ hr => Agree.bind (parentB.dec_at hr) fun _ _ hr =>
        Agree.bind (BCodec.string.dec_at hr) fun _ _ hr => Agree.pure hr
    by_cases h2 : x = 2
    · subst h2; simp [trawTag, trawC]
      exact Agree.map (BCodec.decNatB_ok arr r hr) fun _ _ hr' => Agree.some hr'
    by_cases h3 : x = 3
    · subst h3; simp only [trawTag, ↓reduceIte]
      exact Agree.bind (BCodec.nat.dec_at hr) fun _ _ hr => Agree.bind (parentB.dec_at hr) fun _ _ hr =>
        Agree.bind (BCodec.string.dec_at hr) fun _ _ hr =>
          Agree.bind (tkindB.dec_at hr) fun _ _ hr => Agree.pure hr
    simp [trawTag, trawC, h0, h1, h2, h3]; exact Agree.none

def pathB : BCodec pathC := BCodec.list BCodec.string

def metaB : BCodec metaC := BCodec.iso (BCodec.prod BCodec.string BCodec.string) _ _ _

/-- `ceditB`'s decoder after the tag byte `x`; `j` is the index after it. -/
def ceditTag (arr : ByteArray) (x : UInt8) (j : Nat) : Option (CEdit × Nat) :=
    if x = 0 then do
      let (n, j) ← BCodec.decNatB arr j
      let (r, j) ← trawB.dec arr j
      pure (.tree n r, j)
    else if x = 1 then do
      let (k, j) ← BCodec.string.dec arr j
      let (ks, j) ← (BCodec.list BCodec.string).dec arr j
      let (n, j) ← BCodec.decNatB arr j
      let (r, j) ← lrawB.dec arr j
      pure (.line k ks n r, j)
    else none

def ceditB : BCodec cedit where
  enc e buf := match e with
    | .tree i r => trawB.enc r (BCodec.encNatB i (buf.push 0))
    | .line k ks i r =>
      lrawB.enc r (BCodec.encNatB i ((BCodec.list BCodec.string).enc ks (BCodec.string.enc k (buf.push 1))))
  dec arr i := if h : i < arr.size then ceditTag arr arr[i] (i + 1) else none
  enc_ok e buf := by
    cases e <;> simp [cedit, trawB.enc_ok, lrawB.enc_ok, BCodec.string.enc_ok,
      (BCodec.list BCodec.string).enc_ok, BCodec.encNatB_ok, List.append_assoc]
  dec_ok arr := BCodec.dec_ok_of_suffix fun r h => tag_ok h rfl fun x r _ hr => by
    by_cases h0 : x = 0
    · subst h0; simp only [ceditTag, ↓reduceIte]
      exact Agree.bind (BCodec.nat.dec_at hr) fun _ _ hr => Agree.bind (trawB.dec_at hr) fun _ _ hr =>
        Agree.pure hr
    by_cases h1 : x = 1
    · subst h1; simp only [ceditTag, ↓reduceIte]
      exact Agree.bind (BCodec.string.dec_at hr) fun _ _ hr =>
        Agree.bind ((BCodec.list BCodec.string).dec_at hr) fun _ _ hr =>
        Agree.bind (BCodec.nat.dec_at hr) fun _ _ hr => Agree.bind (lrawB.dec_at hr) fun _ _ hr =>
        Agree.pure hr
    simp [ceditTag, cedit, h0, h1]; exact Agree.none

def cobjB : BCodec cobjC :=
  BCodec.iso (BCodec.prod BCodec.nat (BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod (BCodec.list pathB)
    (BCodec.prod metaB (BCodec.prod (BCodec.list ceditB)
      (BCodec.list (BCodec.prod BCodec.nat BCodec.barr))))))) _ _ _

def ckptB : BCodec ckptC :=
  BCodec.iso (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
    (BCodec.prod BCodec.bytes (BCodec.prod (BCodec.list cobjB) (BCodec.prod (BCodec.list BCodec.nat)
    (BCodec.prod (BCodec.list (BCodec.prod pathB (BCodec.list BCodec.nat)))
    (BCodec.prod (BCodec.option BCodec.nat) (BCodec.prod (BCodec.list (BCodec.prod BCodec.nat BCodec.barr))
    (BCodec.prod (BCodec.list BCodec.bytes) (BCodec.list (BCodec.prod BCodec.nat BCodec.bytes))))))))))))
    _ _ _

/-! ## Framing -/

theorem foldl_loop {β : Type} (f : β → UInt8 → β) (as : ByteArray) :
    ∀ i j b, j + i = as.size →
      ByteArray.foldlM.loop (m := Id) (fun b x => pure (f b x)) as as.size (Nat.le_refl _) i j b =
        (as.toList.drop j).foldl f b
  | 0, j, b, h => by
    unfold ByteArray.foldlM.loop
    have : as.toList.drop j = [] := by simp; omega
    split <;> simp [this] <;> rfl
  | i + 1, j, b, h => by
    unfold ByteArray.foldlM.loop
    have hj : j < as.size := by omega
    simp only [hj, ↓reduceDIte]
    rw [BA.drop_cons as hj, List.foldl_cons]
    exact foldl_loop f as i (j + 1) _ (by omega)

/-- `ByteArray.foldl` over the whole array is the list fold. -/
theorem foldl_eq {β : Type} (f : β → UInt8 → β) (init : β) (as : ByteArray) :
    as.foldl f init = as.toList.foldl f init := by
  simp only [ByteArray.foldl, ByteArray.foldlM, Nat.le_refl, ↓reduceDIte, Nat.sub_zero]
  exact foldl_loop f as as.size 0 init (by omega)

/-- 64-bit FNV-1a of an array (`fnv1a`). -/
def fnv1aB (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

theorem fnv1aB_eq (b : ByteArray) : fnv1aB b = fnv1a b.toList := by
  simp [fnv1aB, fnv1a, foldl_eq]

/-- Frame checksum of an array (`checksum`). -/
def checksumB (b : ByteArray) : Bytes := u64Bytes (fnv1aB b)

theorem checksumB_eq (b : ByteArray) : checksumB b = checksum b.toList := by
  simp [checksumB, checksum, fnv1aB_eq]

theorem toList_toByteArray (l : Bytes) : l.toByteArray.toList = l := by
  simp [BA.toList_eq]

@[simp] theorem toList_emptyWithCapacity (n : Nat) : (ByteArray.emptyWithCapacity n).toList = [] := by
  simp [BA.toList_eq, ByteArray.emptyWithCapacity]; rfl

/-- One frame (`frame`). -/
def frameB (p : ByteArray) : ByteArray :=
  BCodec.encNatB p.size ByteArray.empty ++ p ++ (checksumB p).toByteArray

theorem frameB_eq (p : ByteArray) : (frameB p).toList = frame p.toList := by
  simp [frameB, frame, BCodec.encNatB_ok, checksumB_eq, toList_toByteArray]

theorem readFrames_some {b p r : Bytes} (h : unframe b = some (p, r)) :
    readFrames b = (p :: (readFrames r).1, (readFrames r).2) := by
  rw [readFrames]
  split
  · rename_i q r' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

/-- `readCkpt` reads exactly one frame. -/
theorem readCkpt_eq (b : Bytes) :
    readCkpt b = match unframe b with
      | some (p, []) => ckptC.decode p
      | _ => none := by
  unfold readCkpt
  cases h : unframe b with
  | none => simp [readFrames_none h]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [readFrames_some h]
    cases r with
    | nil => simp [readFrames_nil]
    | cons x r =>
      cases h' : unframe (x :: r) with
      | none => simp [readFrames_none h']
      | some qr =>
        obtain ⟨q, r'⟩ := qr
        simp [readFrames_some h']

/-- Decode a checkpoint file (`readCkpt`): one frame holding a `Ckpt`. -/
def readCkptB (b : ByteArray) : Option Ckpt :=
  match BCodec.decNatB b 0 with
  | none => none
  | some (n, j) =>
    if j + n + 8 = b.size then
      let p := b.extract j (j + n)
      if (b.extract (j + n) b.size).toList = checksumB p then ckptB.decode p else none
    else none

theorem readCkptB_eq (b : ByteArray) : readCkptB b = readCkpt b.toList := by
  rw [readCkpt_eq]
  obtain ⟨h1, h2⟩ := BCodec.nat.dec_ok b 0 (Nat.zero_le _)
  simp only [List.drop_zero] at h1 h2
  unfold readCkptB unframe
  have h1 : BCodec.decNatB b 0 = (decNat b.toList).map (fun p => (p.1, b.size - p.2.length)) := h1
  have h2 : ∀ p, decNat b.toList = some p → p.2 <:+ b.toList := h2
  rw [h1]
  cases hd : decNat b.toList with
  | none => simp
  | some nr =>
    obtain ⟨n, r⟩ := nr
    have hr := h2 _ hd
    have hdr := BA.drop_pos hr
    have hl := hr.length_le
    simp only [BA.length_toList] at hl
    simp only [Option.map_some]
    by_cases hn : r.length = n + 8
    · have hj : b.size - r.length + n + 8 = b.size := by omega
      simp only [hj, ↓reduceIte]
      have e1 : (b.extract (b.size - r.length) (b.size - r.length + n)).toList = r.take n := by
        rw [BA.toList_extract, hdr]; congr 1; omega
      have e2 : (b.extract (b.size - r.length + n) b.size).toList = r.drop n := by
        rw [BA.toList_extract, ← List.drop_drop, hdr, List.take_of_length_le (by simp; omega)]
      have e3 : (r.drop n).take 8 = r.drop n := List.take_of_length_le (by simp; omega)
      have e4 : r.drop (n + 8) = [] := by simp; omega
      have hle : n + 8 ≤ r.length := by omega
      simp only [e2, checksumB_eq, e1, e3, e4, hle, true_and]
      by_cases hc : r.drop n = checksum (r.take n)
      · simp only [hc, ↓reduceIte, ckptB.decode_eq, e1]
      · simp only [hc, ↓reduceIte]
    · have hj : ¬ b.size - r.length + n + 8 = b.size := by omega
      simp only [hj, ↓reduceIte]
      by_cases hc : n + 8 ≤ r.length ∧ (r.drop n).take 8 = checksum (r.take n)
      · simp only [hc, and_self, ↓reduceIte]
        obtain ⟨y, ys, hy⟩ : ∃ y ys, r.drop (n + 8) = y :: ys := by
          cases h' : r.drop (n + 8) with
          | nil => simp at h'; omega
          | cons y ys => exact ⟨y, ys, rfl⟩
        rw [hy]
      · simp only [hc, ↓reduceIte]

/-! ## `runC` with the checkpoint as a `ByteArray` -/

/-- `CAct` with the checkpoint as a `ByteArray`. -/
inductive CActB where
  | act (a : Action)
  | writeHead (b : ByteArray)
  | needObjects

def CActB.toCAct : CActB → CAct
  | .act a => .act a
  | .writeHead b => .writeHead b.toList
  | .needObjects => .needObjects

/-- `peekLog` on an array. -/
def peekLogB (b : ByteArray) : Option (Nat × Nat) := do
  let (_, j) ← BCodec.decNatB b 0
  let (_, j) ← BCodec.decNatB b j
  let (_, j) ← BCodec.decNatB b j
  BCodec.decNatB b j

theorem peekLogB_ok (b : ByteArray) : Agree b (peekLogB b) (peekLog b.toList) := by
  have h0 := BCodec.nat.dec_at (List.suffix_refl b.toList)
  simp only [BA.length_toList, Nat.sub_self] at h0
  exact Agree.bind h0 fun _ _ hr => Agree.bind (BCodec.nat.dec_at hr) fun _ _ hr =>
    Agree.bind (BCodec.nat.dec_at hr) fun _ _ hr => BCodec.nat.dec_at hr

def peekLogLenB (b : ByteArray) : Option Nat := (peekLogB b).map (·.1)

theorem peekLogLenB_eq (b : ByteArray) : peekLogLenB b = peekLogLen b.toList := by
  unfold peekLogLenB peekLogLen
  rw [(peekLogB_ok b).eq, Option.map_map]
  rfl

/-- `loadC0`, reading the checkpoint with `readCkptB`. -/
def loadCB0 (ck : ByteArray) (log : Bytes) (objs : Option Bytes) : Loaded :=
  match readCkptB ck with
  | none => loadFull objs log
  | some k =>
    let covered := log.take k.logLen
    if !(covered.length == k.logLen && covered.drop (k.logLen - k.lastFrame.length) == k.lastFrame) then
      loadFull objs log else
    match k.toState with
    | none => loadFull objs log
    | some st0 =>
      let suffix := log.drop k.logLen
      if suffix.isEmpty then .ok st0 k.objLen 0 else
      match objs with
      | none => .needObjects
      | some ob =>
        let (newObjs, otail) := readFrames (ob.drop k.objLen)
        if !otail.isEmpty then .err "torn tail in .mochi/objects (run `mochi recover`)" else
        match newObjs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st0.objs with
        | none => .err "hash collision in .mochi/objects"
        | some os => match readRecords Codec.bytes suffix with
          | (some rs, true) => match rs.foldlM FState.replay { st0 with objs := os } with
            | .ok st => .ok st ob.length rs.length
            | .error e => .err e
          | (_, false) => .err "torn tail in .mochi/log (run `mochi recover`)"
          | (none, _) => .err "undecodable record in .mochi/log"

theorem loadCB0_eq (ck : ByteArray) (log : Bytes) (objs : Option Bytes) :
    loadCB0 ck log objs = loadC0 ck.toList log objs := by
  unfold loadCB0 loadC0
  rw [readCkptB_eq]
  rfl

/-- `loadC`, reading the checkpoint with `peekLogLenB` and `readCkptB`. -/
def loadCB (ck : ByteArray) (log : Bytes) (objs : Option Bytes) : Loaded :=
  if objs.isNone && peekLogLenB ck != some log.length then .needObjects else loadCB0 ck log objs

theorem loadCB_eq (ck : ByteArray) (log : Bytes) (objs : Option Bytes) :
    loadCB ck log objs = loadC ck.toList log objs := by
  unfold loadCB loadC
  rw [peekLogLenB_eq, loadCB0_eq]

/-- `ckptActs`, encoding the checkpoint with `ckptB` and `frameB`. -/
def ckptActsB (pending : Nat) (st : FState) (objLen logLen : Nat) (lastFrame : Bytes) : List CActB :=
  if pending < ckptEvery then [] else
    [.writeHead (frameB (ckptB.enc (st.toCkpt objLen logLen lastFrame) (ByteArray.emptyWithCapacity 65536)))]

theorem ckptActsB_eq (pending : Nat) (st : FState) (objLen logLen : Nat) (lastFrame : Bytes) :
    (ckptActsB pending st objLen logLen lastFrame).map CActB.toCAct = ckptActs pending st objLen logLen lastFrame := by
  unfold ckptActsB ckptActs
  split
  · rfl
  · simp only [List.map_cons, List.map_nil, CActB.toCAct, frameB_eq, ckptB.enc_ok, toList_emptyWithCapacity,
      List.nil_append]

/-- `runC` with the checkpoint read and written as a `ByteArray`. -/
def runCB (cmd : Cmd) (ck : ByteArray) (log : Bytes) (objs : Option Bytes) (files : List (List String × Bytes)) :
    List CActB :=
  match cmd with
  | .init => (Fast.run .init [] [] []).map .act ++ [.writeHead ByteArray.empty]
  | .recover => (Fast.run .recover (objs.getD []) log []).map .act
  | cmd =>
    match (if needsFull cmd then loadFull objs log else loadCB ck log objs) with
    | .needObjects => [.needObjects]
    | .err e => [.act (.err (e ++ "\n"))]
    | .ok st objLen pending => match cmd with
      | .snapshot _ on ag it rd =>
        if !wfB (mkWorkspace files) then [.act (.err "the directory is not a valid workspace\n")] else
        match st.doSnapshot (mkWorkspace files) on ag it rd with
        | .ok (st', acts) => acts.map .act ++
            ckptActsB (pending + (if on.isNone then 2 else 1)) st'
              (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      | .mergeHeads ag it => match st.doMergeHeads ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActsB (pending + 2) st'
              (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      -- C27-R-modes-land
      | .chmods ag it ops => match st.doChmods ops ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActsB (pending + 2) st'
              (objLen + (appended objFile acts).length) (log.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))]
      | .log => st.showLog.map .act
      | .show none p => (FState.showView st.headView p).map .act
      | .show (some i) p =>
        if st.mainSet.contains i then (FState.showView (st.changeView i) p).map .act
        else [.act (.err s!"change {i} has not landed\n")]
      | .merge c => match st.land c with
        | some st' =>
          let r := writeRecords Codec.bytes [.land c]
          [.act (.append logFile r), .act (say s!"change {c} landed\n")] ++
            ckptActsB (pending + 1) st' objLen (log.length + r.length) (lastFrameOf r)
        | none => [.act (.err s!"cannot land change {c}\n")]
      | _ => []

/-- `runCB` is `runC`, up to `toList` on the checkpoint read and the checkpoints written. -/
theorem runCB_eq (cmd : Cmd) (ck : ByteArray) (log : Bytes) (objs : Option Bytes)
    (files : List (List String × Bytes)) :
    (runCB cmd ck log objs files).map CActB.toCAct = runC cmd ck.toList log objs files := by
  unfold runCB runC
  split
  · simp [CActB.toCAct, Function.comp_def]
  · simp [CActB.toCAct, Function.comp_def]
  · simp only [loadCB_eq]
    generalize (if needsFull cmd = true then loadFull objs log else loadC ck.toList log objs) = L
    cases L with
    | needObjects => rfl
    | err e => rfl
    | ok st objLen pending =>
      cases cmd <;> simp only <;> (try split) <;> (try split) <;>
        simp_all [List.map_append, ckptActsB_eq, CActB.toCAct, Function.comp_def]

end Mochi.Impl.Fast
