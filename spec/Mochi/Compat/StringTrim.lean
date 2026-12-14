import Init

-- Checking and declaring this compatibility name needs only Init's macro API.
-- Importing the command elaborator here also links it into every disk client.
open Lean in
local macro "mochi_string_trim_compat" : command => do
  if ← Macro.hasDecl `String.trim then
    return ⟨mkNullNode #[]⟩
  else
    let declaration := mkIdent `String.trim
    `(def $declaration:ident (value : String) : String := value.trimAscii.copy)

mochi_string_trim_compat

namespace Mochi.Compat

/-- The compatibility name has the same body as the production toolchain's trim. -/
theorem string_trim_eq (value : String) : value.trim=value.trimAscii.copy := rfl

end Mochi.Compat

