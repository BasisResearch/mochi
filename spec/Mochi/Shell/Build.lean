import Std

/-! Build work runs outside the workspace lock. The managed profile names a
trusted installation of the driver and scheduler. Never load a Python program
from the checkout on a workspace lifecycle event. -/
namespace Mochi.Shell.Build

def enabled : IO Bool := return (← IO.getEnv "MOCHI_BUILD_PROFILE").isSome

def invoke (op : String) (args : List String) : IO UInt32 := do
  let some profile ← IO.getEnv "MOCHI_BUILD_PROFILE" | do
    (← IO.getStderr).putStrLn "error: the Mochi build service has not been provisioned"
    return 1
  let path := System.FilePath.mk profile
  let some dir := path.parent | throw (IO.userError "expected an absolute build profile")
  unless path.isAbsolute do throw (IO.userError "expected an absolute build profile")
  let script := if op == "serve" then "store.py" else "driver.py"
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["-E", "-s", "-B", (dir / script).toString, op] ++ args.toArray
    stdin := .null }
  child.wait

def after (op dir : String) : IO Unit := do
  unless ← enabled do return
  try
    let code ← invoke op [dir]
    if code != 0 then
      (← IO.getStderr).putStrLn s!"warning: workspace saved, build store {op} failed ({code})"
  catch e =>
    (← IO.getStderr).putStrLn s!"warning: workspace saved, build store {op} failed ({e})"

end Mochi.Shell.Build
