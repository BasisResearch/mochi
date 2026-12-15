import MochiMread.LineErrorWholeWorld

namespace Mochi.Machine.Mread

/-- The unchanged five-cell row guard supplies the line helper's native no-wrap index bound. -/
theorem line_guarded_row_bound (size count row : Nat) (sizeBound : size<2^64)
    (countValid : count≤if size<16 then 0 else (size-16)/8)
    (rowInside : row<count/5) : 5*row≤(2^64-1-16)/8 := by
  by_cases short : size<16
  · simp only [short,↓reduceIte] at countValid
    omega
  · simp only [short,↓reduceIte] at countValid
    omega

end Mochi.Machine.Mread
