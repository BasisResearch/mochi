import Mochi.Foot.Check.LandRead

/-! P6's complete-plan and component differential checks. The planner
keeps explicit compatibility paths for deferred cases. -/
def main (args : List String) : IO UInt32 := LandReadCheck.main args
