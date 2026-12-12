import Mochi.Disk.Mmap
import Mochi.Disk.RTab2

/-!
# C27-T-M2: `mread`'s reads of format 2, in Lean (the target for kraken)

Each command of `tools/mread/mread.c` over format 2, written as a function of the
bytes of the table files, one step per C statement: the same guards, the same
binary searches, the same order of output. Its result is what the process does:
the bytes it writes to standard output, then either success or an exit code with
the message it writes to standard error (output written before a failure stays
written, as `die3` flushes first).

What is proved here: a packed text cell decodes to the span and flag it was packed
from (`spanOf_cellOf`). What is tested: these reads equal `mread` on every key of
Mochi and Cove and on damaged tables, and equal the client (board C27-T-M2). What
kraken proves: `mread`'s machine code equals these functions. What remains to
prove: these functions over the tables `R2.build` writes equal the forge's
answers (`Forge.CliText` over `Api.answer`), and `R2.update` writes the tables
`R2.build` would (the statements are `ReadsOK` and `UpdateOK` below).
-/

namespace Mochi.Disk.R2.Read

open Mochi.Disk

/-- The files of `DIR/r` and the objects, as bytes. -/
structure T where
  obj : ByteArray
  lines : ByteArray
  ekeys : ByteArray
  big : ByteArray
  chg : ByteArray
  pairs : ByteArray
  ed : ByteArray
  el : ByteArray
  fl : ByteArray
  hk : ByteArray
  files : ByteArray
  fpaths : ByteArray
  fino : ByteArray

/-- Output so far; failure: exit code and message. -/
abbrev RM := ExceptT (Nat × String) (StateM ByteArray)

def damagedMsg : String := "mread: table damaged; run `mochi mirror DIR --verify`"

def damaged {α} : RM α := throw (4, damagedMsg)

def put (b : ByteArray) : RM Unit := modify (· ++ b)
def putS (s : String) : RM Unit := put s.toUTF8

/-- `cell` (= `cellM`). -/
def cell (t : ByteArray) (c : Nat) : Nat := if c > (2 ^ 64 - 1 - 16) / 8 then 0 else rdU64 t (16 + 8 * c)

/-- `rows`: the header's count behind `need_count`, in rows of `w`. -/
def rows (t : ByteArray) (w : Nat) : RM Nat := do
  let cin := if t.size < 16 then 0 else (t.size - 16) / 8
  if rdU64 t 8 > cin then damaged
  return rdU64 t 8 / w

/-- `put_slice`. -/
def putSlice (m : ByteArray) (o n : Nat) : RM Unit := do
  if n > m.size ∨ o > m.size - n then damaged
  put (m.extract o (o + n))

def esc : Nat := 2 ^ 62
def flagB : Nat := 2 ^ 63

/-- `span_of` without the `big` rows: offset, length, not-UTF-8. -/
def spanOf (c : Nat) : Nat × Nat × Bool :=
  (c % 2 ^ 37, c / 2 ^ 37 % 2 ^ 25, c / 2 ^ 63 % 2 == 1)

theorem spanOf_pack (o n : Nat) (lat : Bool) (ho : o < 2 ^ 37) (hn : n < 2 ^ 25) :
    spanOf (o + n * 2 ^ 37 + lat.toNat * R2.flag) = (o, n, lat) ∧
      (o + n * 2 ^ 37 + lat.toNat * R2.flag) / 2 ^ 62 % 2 = 0 := by
  have hK : (0 : Nat) < 2 ^ 37 := Nat.two_pow_pos 37
  have hmod : (o + n * 2 ^ 37) % 2 ^ 37 = o := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  have hdiv : (o + n * 2 ^ 37) / 2 ^ 37 = n := by
    rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt ho, Nat.zero_add]
  have hlt : o + n * 2 ^ 37 < 2 ^ 62 := by
    have : n * 2 ^ 37 + 2 ^ 37 ≤ 2 ^ 25 * 2 ^ 37 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn
    have e : (2 : Nat) ^ 25 * 2 ^ 37 = 2 ^ 62 := by rw [← Nat.pow_add]
    omega
  have h62 : (o + n * 2 ^ 37) / 2 ^ 62 = 0 := Nat.div_eq_of_lt hlt
  have h63 : (o + n * 2 ^ 37) / 2 ^ 63 = 0 :=
    Nat.div_eq_of_lt (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide)))
  unfold spanOf R2.flag
  cases lat
  · rw [Bool.toNat_false, Nat.zero_mul, Nat.add_zero, hmod, hdiv, Nat.mod_eq_of_lt hn, h63, h62]
    exact ⟨rfl, rfl⟩
  · rw [Bool.toNat_true, Nat.one_mul]
    have e1 : (2 : Nat) ^ 63 = 2 ^ 26 * 2 ^ 37 := by rw [← Nat.pow_add]
    have e2 : (2 : Nat) ^ 63 = 2 * 2 ^ 62 := by rw [← Nat.pow_succ']
    have e3 : (2 : Nat) ^ 26 = 2 * 2 ^ 25 := by rw [← Nat.pow_succ']
    have a1 : (o + n * 2 ^ 37 + 2 ^ 63) % 2 ^ 37 = o := by
      rw [e1, Nat.add_mul_mod_self_right, hmod]
    have a2 : (o + n * 2 ^ 37 + 2 ^ 63) / 2 ^ 37 % 2 ^ 25 = n := by
      rw [e1, Nat.add_mul_div_right _ _ hK, hdiv, e3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
    have a3 : (o + n * 2 ^ 37 + 2 ^ 63) / 2 ^ 63 = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos 63), h63]
    have a4 : (o + n * 2 ^ 37 + 2 ^ 63) / 2 ^ 62 % 2 = 0 := by
      rw [e2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 62), h62]
    rw [a1, a2, a3, a4]
    exact ⟨rfl, rfl⟩

/-- A cell that `cellOf` packs decodes to its span and flag, and has no escape bit. -/
theorem spanOf_cellOf {o n : Nat} {lat : Bool} {c : Nat} (h : R2.cellOf o n lat = some c) :
    spanOf c = (o, n, lat) ∧ c / 2 ^ 62 % 2 = 0 := by
  unfold R2.cellOf at h
  split at h
  · rename_i hf
    cases h
    exact spanOf_pack o n lat hf.1 hf.2
  · cases h

/-- `span_of`. -/
def spanAt (t : T) (c : Nat) : RM (Nat × Nat × Bool) := do
  if c / esc % 2 == 1 then
    let r := c % esc
    if r ≥ (← rows t.big 2) then damaged
    let l := cell t.big (2 * r + 1)
    return (cell t.big (2 * r), l % flagB, l / flagB % 2 == 1)
  return spanOf c

/-- The forge's `lineText` of bytes that are not UTF-8: each byte as a character. -/
def latin1 (b : ByteArray) : ByteArray :=
  b.foldl (fun acc u => if u < 0x80 then acc.push u
    else (acc.push ((0xC0 : UInt8) ||| (u >>> 6))).push ((0x80 : UInt8) ||| (u &&& 0x3F))) .empty

/-- `put_text`. -/
def putText (t : T) (c : Nat) : RM Unit := do
  let (o, n, lat) ← spanAt t c
  if !lat then putSlice t.obj o n
  else
    if n > t.obj.size ∨ o > t.obj.size - n then damaged
    put (latin1 (t.obj.extract o (o + n)))

/-- `put_raw`. -/
def putRaw (t : T) (c : Nat) : RM Unit := do
  let (o, n, _) ← spanAt t c
  putSlice t.obj o n

/-- `line_of`. -/
def lineOf (t : T) (k : Nat) : RM (Nat × Nat) := do
  let st := if k == 0 then 0 else cell t.chg (5 * (k - 1))
  let en := cell t.chg (5 * k)
  if st > en then damaged
  return (st, en)

/-- `cmd_log`. -/
def log (t : T) (n : Nat) : RM Unit := do
  let r ← rows t.chg 5
  if r == 0 ∨ n == 0 then putS "no changes\n"; return
  for i in List.range (min n r) do
    let (st, en) ← lineOf t (r - 1 - i)
    putSlice t.lines st (en - st)

/-- `path_cmp`: file row `r`'s path against `p`. -/
def pathCmp (t : T) (r : Nat) (p : ByteArray) : RM Ordering := do
  let o := cell t.files (8 * r); let l := cell t.files (8 * r + 1)
  if l > t.fpaths.size ∨ o > t.fpaths.size - l then damaged
  let q := t.fpaths.extract o (o + l)
  let m := min l p.size
  match (List.range m).find? (fun j => q[j]! != p[j]!) with
  | some j => return if q[j]! < p[j]! then .lt else .gt
  | none => return compare l p.size

/-- `file_row`: binary search over the path-sorted file table. -/
def fileRow (t : T) (p : ByteArray) : RM (Option Nat) := do
  let mut lo := 0
  let mut hi ← rows t.files 8
  for _ in List.range (hi + 1) do
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      match ← pathCmp t mid p with
      | .eq => return some mid
      | .lt => lo := mid + 1
      | .gt => hi := mid
  return none

def bits : Nat := 2 ^ 23

/-- `cmd_history`. -/
def history (t : T) (p : ByteArray) : RM Unit := do
  let n := p.size
  let nf ← rows t.files 8
  let mut inos : Std.HashSet Nat := {}
  for r in List.range nf do
    let o := cell t.files (8 * r); let l := cell t.files (8 * r + 1); let f := cell t.files (8 * r + 2)
    if l > t.fpaths.size ∨ o > t.fpaths.size - l then damaged
    let q := t.fpaths.extract o (o + l)
    let under := n == 0 || (l ≥ n && (List.range n).all (fun j => q[j]! == p[j]!) && (l == n || q[n]! == 47))
    if under then
      if f ≥ bits then throw (2, "mread: an inode is past this reader's limit")
      inos := inos.insert f
  let np ← rows t.pairs 2
  let nc ← rows t.chg 5
  let mut ks : Std.HashSet Nat := {}
  let mut top := 0
  if !inos.isEmpty then
    for i in List.range np do
      let f := cell t.pairs (2 * i); let k := cell t.pairs (2 * i + 1)
      if f < bits && inos.contains f then
        if k ≥ nc then damaged
        ks := ks.insert k
        top := max top (k + 1)
  if ks.isEmpty then putS "no changes\n"; return
  for j in List.range top do
    let k := top - 1 - j
    if ks.contains k then
      let (st, en) ← lineOf t k
      putSlice t.lines st (en - st)

def noFile (p : String) : Nat × String := (1, s!"error: no file {p} on main")

/-- `cmd_blame`. -/
def blame (t : T) (ps : String) : RM Unit := do
  let some r ← fileRow t ps.toUTF8 | throw (noFile ps)
  let st := cell t.files (8 * r + 3); let hs := cell t.files (8 * r + 6); let hn := cell t.files (8 * r + 7)
  let nh ← rows t.hk 3
  let nl ← rows t.fl 1
  let nc ← rows t.chg 5
  if st % 2 == 1 ∨ hn == 0 then putS "no changes\n"; return
  if hn > nh ∨ hs > nh - hn then damaged
  for h in List.range' hs hn do
    let l0 := cell t.hk (3 * h); let lc := cell t.hk (3 * h + 1); let k := cell t.hk (3 * h + 2)
    if k ≥ nc ∨ lc > nl ∨ l0 > nl - lc then damaged
    let pl := cell t.chg (5 * k + 1)
    let (ls, le) ← lineOf t k
    if pl > le - ls then damaged
    for l in List.range' l0 lc do
      putSlice t.lines ls pl
      putS "| "
      putText t (cell t.fl l)
      putS "\n"

/-- `cmd_show_file`. -/
def showFile (t : T) (ps : String) : RM Unit := do
  let some r ← fileRow t ps.toUTF8 | throw (noFile ps)
  let st := cell t.files (8 * r + 3); let ls := cell t.files (8 * r + 4); let ln := cell t.files (8 * r + 5)
  let nl ← rows t.fl 1
  if st / 2 % 2 == 1 then throw (1, s!"error: {ps} is conflicted on main")
  if ln > nl ∨ ls > nl - ln then damaged
  for l in List.range' ls ln do
    if l > ls then putS "\n"
    putRaw t (cell t.fl l)

/-- `cmd_show_change` (`miss`: `--miss C`, else 1 with the message). -/
def showChange (t : T) (id : Nat) (arg : String) (miss : Nat := 1) : RM Unit := do
  let nc ← rows t.chg 5
  let some k := (List.range nc).find? (fun k => cell t.chg (5 * k + 2) == id) |
    throw (if miss != 1 then (miss, "")
      else (1, s!"error: no change {arg} in the mirror (it holds the changes landed on main)"))
  let e0 := cell t.chg (5 * k + 3); let en := cell t.chg (5 * k + 4)
  let ne ← rows t.ed 6
  let nl ← rows t.el 1
  let nf ← rows t.files 8
  let ni ← rows t.fino 2
  let (ls, le) ← lineOf t k
  putSlice t.lines ls (le - ls)
  if en > ne ∨ e0 > ne - en then damaged
  for e in List.range' e0 en do
    let ino := cell t.ed (6 * e); let lo := cell t.ed (6 * e + 1); let ll := cell t.ed (6 * e + 2)
    let l0 := cell t.ed (6 * e + 3); let nd := cell t.ed (6 * e + 4); let nn := cell t.ed (6 * e + 5)
    putS "--- "
    let mut fr : Option Nat := none
    if ino > 0 then
      let mut lo2 := 0
      let mut hi2 := ni
      for _ in List.range (ni + 1) do
        if lo2 < hi2 && fr.isNone then
          let mid := lo2 + (hi2 - lo2) / 2
          let v := cell t.fino (2 * mid)
          if v == ino - 1 then fr := some (cell t.fino (2 * mid + 1))
          else if v < ino - 1 then lo2 := mid + 1 else hi2 := mid
    match fr with
    | some r =>
      if r ≥ nf then damaged
      putSlice t.fpaths (cell t.files (8 * r)) (cell t.files (8 * r + 1))
    | none => putSlice t.ekeys lo ll
    putS "\n"
    if nd > nl ∨ nn > nl - nd ∨ l0 > nl - nd - nn then damaged
    for l in List.range' l0 (nd + nn) do
      putS (if l < l0 + nd then "-" else "+")
      putText t (cell t.el l)
      putS "\n"

/-- Run a read: what is written to standard output, and the failure if any. -/
def run (m : RM Unit) : ByteArray × Option (Nat × String) :=
  match (m.run).run .empty with
  | (.ok (), out) => (out, none)
  | (.error e, out) => (out, some e)

/-- **What remains to prove, stated.** The reads over the tables of a store equal
the client's text of the forge's answers (`answer`: the client's output and exit
for a command, from `Forge.Api.answer` and `Forge.CliText`). -/
def ReadsOK (tabsOf : α → T) (answer : α → List String → ByteArray × Option (Nat × String)) : Prop :=
  ∀ st n p, run (log (tabsOf st) n) = answer st ["log", "-n", toString n] ∧
    run (history (tabsOf st) p.toUTF8) = answer st ["history", p] ∧
    run (blame (tabsOf st) p) = answer st ["blame", p] ∧
    run (showFile (tabsOf st) p) = answer st ["show", "./" ++ p]

/-- An update from the tables of `st` to those of `st'` writes the tables a full
build of `st'` writes. -/
def UpdateOK (build : α → T) (update : α → α → T → T) : Prop :=
  ∀ st st', update st st' (build st) = build st'

end Mochi.Disk.R2.Read
