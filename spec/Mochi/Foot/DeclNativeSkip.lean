import Mochi.Foot.DeclTouched
import Mochi.Foot.LandReportThin

/-! Install the checked line-ID skip before the flat reply caller compiles.
Actual declaration changes retain the original indexed parser. -/
namespace Mochi.Foot.DeclNativeSkip
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def reads (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  if (touched c).isEmpty then [] else
    if DeclTouched.touches v c then NativeThin.declReadsIndexed v c span else []

theorem reads_eq (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    reads v c span = NativeThin.declReadsIndexed v c span := by
  simp only [reads,NativeThin.declReadsIndexed_eq]
  change DeclTouched.fast v c span = ReplyRd.declReadsV v c span
  exact (DeclTouched.fast_eq v c span).trans (DeclEmpty.fast_eq v c span)

@[csimp] theorem indexed_eq_reads : @NativeThin.declReadsIndexed = @reads := by
  funext v c span
  exact (reads_eq v c span).symm

#print axioms reads_eq
#print axioms indexed_eq_reads
end Mochi.Foot.DeclNativeSkip
