import Mochi.Shell.AppendCheck

/-! Array form of the existing post-append check. The accepted WAL batch already
has certified canonical framed bytes, so checking them needs neither decoding
the batch into byte lists nor copying the mapped tail. No lock, recovery,
rollback, error, or successful-append rule changes. -/
namespace Mochi.Shell
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Crash.ArrayWal

def tailIsB (p : String) (start : Nat) (want : ByteArray) : IO Bool := do
  try
    let m ← Mochi.Disk.Mmap.open p
    if m.size != start + want.size then return false
    return m.eqAt start want.size want
  catch _ => return false

theorem tailIsB_eq (p : String) (start : Nat) (want : ByteArray) :
    tailIsB p start want = tailIs p start want.toList := by
  simp only [tailIsB, tailIs, BA.length_toList, Disk.Mmap.eqAt, Disk.Mmap.slice]

def appendedIsB (objSize logSize : Nat) (b : BatchB) : IO Bool := do
  let o ← tailIsB Cli.objFile objSize b.objs
  if !o then return false
  tailIsB Cli.logFile logSize b.recs

theorem appendedIsB_eq (objSize logSize : Nat) (b : BatchB) :
    appendedIsB objSize logSize b = appendedIs objSize logSize b.toBatch := by
  simp only [appendedIsB, appendedIs, tailIsB_eq, BatchB.objs_eq, BatchB.recs_eq]

end Mochi.Shell
