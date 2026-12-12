import Mochi.Foot.Check.LandRead

/-! P6's component checks. Full planner equality remains pending and the
output explicitly distinguishes these checks from the required full test. -/
def main (args : List String) : IO UInt32 := LandReadCheck.main args
