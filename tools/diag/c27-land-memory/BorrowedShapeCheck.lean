import Mochi.Hot.ReplyShapeBorrowed
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def packed (c : Change R) : List (Sum Tree.Op (Path × Lines.Op)) :=
  c.edits.map fun e => match e with
  | ⟨[],o⟩ => .inl o
  | ⟨k :: ks,o⟩ => .inr (k :: ks,o)

def main : IO UInt32 := do
  let o : CObj := ⟨1,[0],[[],["f","1"]],⟨"seed","seed"⟩,
    [.line "f" ["1"] 1 (.del 0),.tree 2 (.rm 1)],[]⟩
  let edits : List CEdit := o.edits ++ [.line "f" ["1"] 99 (.del 0),
    .line "f" ["1"] 100 (.del 0),.line "other" [] 101 (.del 0),.tree 102 (.rm 99)]
  let mut count := 0
  for es in [[],edits,edits.reverse,edits ++ edits,edits.drop 3] do
    for n in [0,1,2,10,99] do
      let obj := {o with id := n,edits := es}
      let old := ReplyShape.compact obj
      let new := ReplyShapeBorrowed.compact obj
      unless old.id == new.id && old.deps == new.deps && old.reads == new.reads &&
          old.info.agent == new.info.agent && old.info.intent == new.info.intent && packed old == packed new do
        throw (IO.userError s!"borrowed shape mismatch {count}")
      count := count+1
  IO.println s!"borrowed shape comparisons {count}; mismatches 0"
  return 0
