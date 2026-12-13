import Lean

open Lean Elab Command in
run_cmd do
  unless (← getEnv).contains `String.trim do
    let declaration := mkIdent `String.trim
    elabCommand (← `(def $declaration:ident (value : String) : String := value.trimAscii.copy))

namespace Mochi.Compat

/-- The compatibility name has the same body as the production toolchain's trim. -/
theorem string_trim_eq (value : String) : value.trim=value.trimAscii.copy := rfl

end Mochi.Compat

