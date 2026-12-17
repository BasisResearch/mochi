import Mochi.Foot.TreePastGroups

/-! Use P5's equal grouped expansion in the shared query producer. The
reference expansion, reader definitions and their statements are unchanged. -/
namespace Mochi.Foot.TreePastGroupsUse

@[csimp] theorem expand_eq_groups : @TreePastSafe.expand = @TreePastGroups.expand := by
  funext index pre es
  exact (TreePastGroups.expand_eq index pre es).symm

#print axioms expand_eq_groups
end Mochi.Foot.TreePastGroupsUse
