#!/bin/sh
# Exercise the actual stream wrappers without a network or a numbered build.
set -eu
cd "$(dirname "$0")/../../../spec"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import Lean'
  sed -n '/^private def projectLabel /,/^private def reportTiming /p' Main.lean | sed '$d'
  cat <<'LEAN'
def main : IO Unit := do
  unless projectLabel "https://mochi.kirancodes.me/kensa?test" == "kensa" do throw (IO.userError "project")
  unless projectLabel "https://example.org/private" == "other" do throw (IO.userError "other")
  unless diagnostic "Authorization: Bearer x" == "sensitive diagnostic withheld" do throw (IO.userError "filter")
  let code ← observeCli do
    IO.eprintln "note: merging"
    IO.eprintln "workspace already exists"
    IO.println "ordinary output"
    return 1
  unless code == 1 && (← failureLine.get) == "workspace already exists" do throw (IO.userError "stderr")
  let _ ← observeCli do
    IO.println "{\"ok\":false,\"error\":\"time cap\",\"exit\":1}"
    return 1
  unless (← failureLine.get) == "time cap" do throw (IO.userError "json")
LEAN
} > "$tmp/Test.lean"
lean --root="$tmp" -c "$tmp/Test.c" "$tmp/Test.lean"
leanc -o "$tmp/test" "$tmp/Test.c"
"$tmp/test" >"$tmp/out" 2>"$tmp/err" || { cat "$tmp/err" "$tmp/out"; exit 1; }
printf '%s\n' 'note: merging' 'workspace already exists' | cmp - "$tmp/err"
printf '%s\n' 'ordinary output' '{"ok":false,"error":"time cap","exit":1}' | cmp - "$tmp/out"
echo "CLI diagnostics OK"
