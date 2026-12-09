import Mochi.Impl.Agent.Dropped
import Std.Data.HashSet

namespace Mochi.Impl.Agent

/-- `eraseDups` with a hash set of the elements seen: linear. -/
def dedupGo {α : Type} [BEq α] [Hashable α] : Std.HashSet α → List α → List α → List α
  | _, acc, [] => acc.reverse
  | s, acc, x :: l => if s.contains x then dedupGo s acc l else dedupGo (s.insert x) (x :: acc) l

def dedupH {α : Type} [BEq α] [Hashable α] (l : List α) : List α := dedupGo {} [] l

theorem dedupGo_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (s : Std.HashSet α) (acc l : List α) :
    dedupGo s acc l = acc.reverse ++ (l.filter (fun y => !s.contains y)).eraseDups := by
  induction l generalizing s acc with
  | nil => simp [dedupGo, List.eraseDups]
  | cons x l ih =>
    by_cases h : s.contains x
    · simp [dedupGo, h, ih]
    · have h' : s.contains x = false := by simpa using h
      have hf : (fun y => !(s.insert x).contains y) = (fun a => !a == x && !s.contains a) := by
        funext y
        rw [Std.HashSet.contains_insert]
        cases hxy : (x == y) <;> cases hyx : (y == x) <;> simp_all [beq_iff_eq]
      simp only [dedupGo, h', ih, List.filter_cons, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false,
        List.eraseDups_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_filter, hf]

theorem dedupH_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (l : List α) : dedupH l = l.eraseDups := by
  simp only [dedupH, dedupGo_eq, Std.HashSet.contains_empty, Bool.not_false,
    List.reverse_nil, List.nil_append]
  rw [List.filter_eq_self.2 (fun _ _ => rfl)]

def writtenInodesH (src : Mochi.Forge.Repo.Src) : List Nat :=
  dedupH (src.landed.flatMap fun c => c.writes.filterMap keyInode)

theorem writtenInodesH_eq (src : Mochi.Forge.Repo.Src) : writtenInodesH src = writtenInodes src := by
  simp only [writtenInodesH, writtenInodes, dedupH_eq]

end Mochi.Impl.Agent
