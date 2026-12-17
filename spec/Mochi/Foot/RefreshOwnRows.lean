import Mochi.Foot.RefreshResult

/-! Owner filtering retains metadata rather than the store's expanded edits.
First-match behavior is preserved even for arbitrary, inconsistent readers. -/
namespace Mochi.Foot.RefreshOwnRows
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

@[noinline] def labels (R : Rd) : List (ChangeId × Meta) :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).map fun o => (o.id,o.info)

theorem labels_eq (R : Rd) :
    labels R = (readStore R).map (fun c => (c.id,c.info)) := by
  change R.storeOrder.toList.filterMap _ =
    (R.storeOrder.toList.filterMap (fun i => (R.obj i).map Thin.expandT)).map _
  rw [List.map_filterMap]
  congr 1
  funext i
  cases R.obj i <;> rfl

def ownRow (L : List (ChangeId × Meta)) (w : String) (r : ChangeId × List Flag) : Bool :=
  (L.find? (·.1 == r.1)).any fun c => c.2.agent == w

theorem ownRow_eq (R : Rd) (w : String) (r : ChangeId × List Flag) :
    ownRow (labels R) w r = RefreshRd.ownRow (readStore R) w r := by
  rw [labels_eq]
  simp only [ownRow,RefreshRd.ownRow,List.find?_map,Option.any_map,Function.comp_def]

/-- Apply the existing hint predicate directly, avoiding another owner filter
through the compiler's old openItems -> openItemsFast -> openItemsOwn chain. -/
@[noinline] def hints (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) : List String :=
  if rows.isEmpty then [] else
  match Mochi.Foot.readItems R rows with
  | .ok its => (its.filter (RefreshRd.hint w)).map (·.id)
  | .error _ => []

theorem hints_eq (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) :
    hints R rows w = RefreshRd.openItems R rows w := by
  exact (show hints R rows w = RefreshRd.openItemsFast R rows w from rfl).trans
    (RefreshRd.openItemsFast_eq R rows w)

@[noinline] def openItems (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) : List String :=
  if rows.isEmpty then [] else
  let L := labels R
  hints R (rows.filter (ownRow L w)) w

theorem openItems_eq (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) :
    openItems R rows w = RefreshRd.openItemsOwn R rows w := by
  have he : ownRow (labels R) w = RefreshRd.ownRow (readStore R) w := funext (ownRow_eq R w)
  simp only [openItems,hints_eq,RefreshRd.openItemsOwn,he]

@[csimp] theorem openItemsOwn_eq_metadata : @RefreshRd.openItemsOwn = @openItems := by
  funext R rows w
  exact (openItems_eq R rows w).symm

/-- Register the original entry too: previously compiled replacement chains
are not recompiled when a downstream target gains a new compiler bridge. -/
@[csimp] theorem openItems_eq_metadata : @RefreshRd.openItems = @openItems := by
  funext R rows w
  exact ((openItems_eq R rows w).trans
    ((RefreshRd.openItemsOwn_eq R rows w).trans
      (RefreshRd.openItemsFast_eq R rows w))).symm

@[csimp] theorem openItemsFast_eq_metadata : @RefreshRd.openItemsFast = @openItems := by
  funext R rows w
  exact ((openItems_eq R rows w).trans
    (RefreshRd.openItemsOwn_eq R rows w)).symm

#print axioms labels_eq
#print axioms ownRow_eq
#print axioms hints_eq
#print axioms openItems_eq
#print axioms openItemsOwn_eq_metadata
#print axioms openItems_eq_metadata
#print axioms openItemsFast_eq_metadata
end Mochi.Foot.RefreshOwnRows
