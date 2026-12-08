import Mochi.Remote.Server
import Mochi.BuildInfo

/-!
# Client upgrades: the decisions (`mochi upgrade`, `docs/mochid.md`)

A deploy publishes, beside the forge, the clients of the protocol version it
deploys:

* `URL/dl/version`: the deployed protocol version, one decimal line;
* `URL/dl/vN/mochi-PLATFORM` and `….sha256`: a client binary of version `N`
  (`PLATFORM` is `linux-x86_64`, `darwin-arm64`, …: `platformOf`);
* `URL/dl/vN/src.tar.gz` and `….sha256`: the source it was built from.

The shell (`Mochi.Shell.Upgrade`, trusted) fetches those files with `curl`,
runs the new binary's `mochi version` and installs it. Everything it decides
is here:

* `upgradeNeeded` reads a reply and says whether this client is older than the
  remote. It is true for every refusal a newer remote sends this client
  (`upgradeNeeded_refusal`, `upgradeNeeded_newer`) and false for every
  ordinary reply of this version (`upgradeNeeded_encodeResp`), so a client
  never upgrades on a reply it can read.
* `needsFetch` decides whether to fetch at all: the remote's protocol is not this
  client's, or it publishes a newer build of the same protocol (`dl/vN/head`, the
  change the clients were built from), so client-side changes reach clients without
  a protocol change (`needsFetch_build`, `needsFetch_sound`).
* `accept` decides whether a downloaded client may replace this one: its
  bytes hash to the published hash and it reports the remote's version
  (`accept_sound`), and the published build when there is one (`acceptBuild`).
-/

namespace Mochi.Remote

open Mochi.Impl (Bytes)

/-! ## Recognising "this client is too old" -/

/-- The words every "client too old" refusal carries (`mismatchMsg`). -/
def upgradeMark : String := "upgrade your mochi client"

/-- Whether `m` is a refusal of client version `c` by a newer remote: the exact
`mismatchMsg c s` for some newer `s` (any version byte), or any text with the
mark (a later remote's rewording). -/
def isUpgradeMsg (c : Nat) (m : String) : Bool :=
  (List.range 256).any (fun s => decide (c < s) && m == mismatchMsg c s) ||
    decide ((m.splitOn upgradeMark).length > 1)

/-- Whether the reply bytes `b` say this client (version `version`) is older
than the remote: a reply in a newer version byte (a remote from before
`respFor`), or a refusal in this version saying so. -/
def upgradeNeeded : Bytes → Bool
  | v :: b =>
    if v = version then
      match C.resp.decode b with
      | some (.fail m) => isUpgradeMsg version.toNat m
      | _ => false
    else decide (version < v)
  | [] => false

/-- A reply in a newer version byte means upgrade. -/
theorem upgradeNeeded_newer (v : UInt8) (b : Bytes) (h : version < v) :
    upgradeNeeded (v :: b) = true := by
  have hne : v ≠ version := fun e => by subst e; exact absurd h (UInt8.lt_irrefl _)
  simp [upgradeNeeded, hne, h]

/-- Every refusal a newer remote (any version `s` above this one) sends this
client means upgrade. -/
theorem upgradeNeeded_refusal (s : Nat) (hs : version.toNat < s) (h256 : s < 256) :
    upgradeNeeded (respFor version (.fail (mismatchMsg version.toNat s))) = true := by
  have hd : C.resp.decode (C.resp.enc (.fail (mismatchMsg version.toNat s))) =
      some (.fail (mismatchMsg version.toNat s)) := by
    have := decodeResp_encodeResp (.fail (mismatchMsg version.toNat s))
    simpa [decodeResp, encodeResp] using this
  simp only [upgradeNeeded, respFor, hd, isUpgradeMsg]
  apply Bool.or_eq_true_iff.mpr; left
  apply List.any_eq_true.mpr
  exact ⟨s, List.mem_range.mpr h256, by simp [hs]⟩

/-- A reply of this version that is not a refusal never means upgrade: a client
upgrades only when it cannot be served. -/
theorem upgradeNeeded_encodeResp (r : Resp) (h : ∀ m, r ≠ .fail m) :
    upgradeNeeded (encodeResp r) = false := by
  have hd : C.resp.decode (C.resp.enc r) = some r := by
    have := decodeResp_encodeResp r
    simpa [decodeResp, encodeResp] using this
  cases r with
  | fail m => exact absurd rfl (h m)
  | _ => simp [upgradeNeeded, encodeResp, hd]

/-- What the client adds to the refusal: the exact command. -/
def upgradeHint (url : String) : String :=
  s!"to upgrade this client, run: mochi upgrade --remote {url}\n" ++
  "(or set MOCHI_AUTO_UPGRADE=1, and a refused command upgrades the client and runs again)\n"

/-! ## Where a deploy publishes clients -/

/-- The published platform name of a target triple (`System.Platform.target`):
`linux-x86_64`, `darwin-arm64`, …; `none` for a system with no published clients. -/
def platformOf (target : String) : Option String :=
  match target.splitOn "-" with
  | arch :: rest =>
    let arch := if arch == "aarch64" then "arm64" else arch
    if rest.any (·.startsWith "darwin") then some s!"darwin-{arch}"
    else if rest.any (· == "linux") then some s!"linux-{arch}"
    else none
  | [] => none

def dlBase (url : String) : String :=
  (if url.endsWith "/" then (url.dropEnd 1).toString else url) ++ "/dl"
def versionUrl (url : String) : String := dlBase url ++ "/version"
def binUrl (url : String) (v : Nat) (plat : String) : String := s!"{dlBase url}/v{v}/mochi-{plat}"
def srcUrl (url : String) (v : Nat) : String := s!"{dlBase url}/v{v}/src.tar.gz"
def headUrl (url : String) (v : Nat) : String := s!"{dlBase url}/v{v}/head"

/-- A published version: one decimal line naming a version byte. -/
def parseVersion (s : String) : Option Nat :=
  match s.trimAscii.toString.toNat? with
  | some n => if n < 256 then some n else none
  | none => none

/-- What `mochi version` prints. -/
def versionLine : String := s!"mochi protocol {version.toNat}\n"

/-- What `mochi version --build` prints. (`mochi version` prints only `versionLine`,
which clients from before builds were published parse exactly.) -/
def buildLine : String := s!"{buildChange}\n"

/-- A published or printed build number: one decimal line. -/
def parseBuild (s : String) : Option Nat := s.trimAscii.toString.toNat?

/-- Whether `mochi upgrade` fetches a client: this client speaks protocol `own` and
is build `ownBuild`; the remote's protocol is `want` and its published build
`published` (if it publishes one). -/
def needsFetch (own ownBuild want : Nat) (published : Option Nat) (force : Bool) : Bool :=
  force || want != own || (match published with | some b => decide (ownBuild < b) | none => false)

/-- A newer build of the same protocol is fetched. -/
theorem needsFetch_build (own ownBuild b : Nat) (force : Bool) (h : ownBuild < b) :
    needsFetch own ownBuild own (some b) force = true := by
  simp [needsFetch, h]

/-- Another protocol is fetched. -/
theorem needsFetch_protocol (own ownBuild want : Nat) (p : Option Nat) (force : Bool) (h : want ≠ own) :
    needsFetch own ownBuild want p force = true := by
  simp [needsFetch, h]

/-- Without `--force`, nothing is fetched only when the protocol is this client's and
no newer build is published. -/
theorem needsFetch_sound (own ownBuild want : Nat) (p : Option Nat)
    (h : needsFetch own ownBuild want p false = false) :
    want = own ∧ ∀ b, p = some b → b ≤ ownBuild := by
  simp only [needsFetch, Bool.false_or, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  refine ⟨by simpa using h.1, fun b hb => ?_⟩
  have := h.2; subst hb; simp at this; omega

/-- The protocol version in a `mochi version` output. -/
def reportedVersion (out : String) : Option Nat :=
  match out.trimAscii.toString.splitOn " " with
  | ["mochi", "protocol", n] => n.toNat?
  | _ => none

/-- A `.sha256` file's hash: its first word, lower case (`sha256sum` format). -/
def publishedHash (s : String) : String :=
  ((s.trimAscii.toString.splitOn " ").headD "").toLower

/-- Whether a downloaded client may replace this one: `want` is the remote's
version, `sha` the published `.sha256`, `hash` the downloaded bytes' SHA-256
and `out` what the downloaded client's `mochi version` printed. -/
def accept (want : Nat) (sha hash out : String) : Bool :=
  publishedHash sha == hash && reportedVersion out == some want

/-- An accepted client is the published bytes and speaks the remote's version. -/
theorem accept_sound (want : Nat) (sha hash out : String) (h : accept want sha hash out = true) :
    publishedHash sha = hash ∧ reportedVersion out = some want := by
  simp [accept] at h; exact h

/-- What this client's `mochi version` says is accepted for its own version. -/
theorem accept_self (sha : String) (h : reportedVersion versionLine = some version.toNat) :
    accept version.toNat sha (publishedHash sha) versionLine = true := by
  simp [accept, h]

/-- `accept`, and when the remote publishes a build, the candidate's
`mochi version --build` output `outBuild` says that build. -/
def acceptBuild (want : Nat) (build : Option Nat) (sha hash out outBuild : String) : Bool :=
  accept want sha hash out && (match build with | some b => parseBuild outBuild == some b | none => true)

theorem acceptBuild_sound (want : Nat) (build : Option Nat) (sha hash out outBuild : String)
    (h : acceptBuild want build sha hash out outBuild = true) :
    publishedHash sha = hash ∧ reportedVersion out = some want ∧ ∀ b, build = some b → parseBuild outBuild = some b := by
  simp only [acceptBuild, Bool.and_eq_true] at h
  refine ⟨(accept_sound _ _ _ _ h.1).1, (accept_sound _ _ _ _ h.1).2, fun b hb => ?_⟩
  have := h.2; subst hb; simpa using this

#guard reportedVersion versionLine == some version.toNat
#guard parseBuild buildLine == some buildChange
#guard parseBuild "74\n" == some 74
#guard parseBuild "<html>" == none
-- brute force: fetch exactly when the protocol differs, a newer build is published, or forced
#guard (List.range 6).all fun own => (List.range 6).all fun ob => (List.range 6).all fun w =>
  ([none] ++ (List.range 6).map some).all fun p => [false, true].all fun f =>
    needsFetch own ob w p f == (f || w != own || p.any (ob < ·))
#guard acceptBuild 3 (some 74) "abc  f" "abc" "mochi protocol 3\n" "74\n"
#guard !acceptBuild 3 (some 74) "abc  f" "abc" "mochi protocol 3\n" "73\n"
#guard !acceptBuild 3 (some 74) "abc  f" "abc" "mochi protocol 3\n" "usage: mochi ...\n"
#guard acceptBuild 3 none "abc  f" "abc" "mochi protocol 3\n" ""
#guard platformOf "arm64-apple-darwin24.6.0" == some "darwin-arm64"
#guard platformOf "aarch64-apple-darwin" == some "darwin-arm64"
#guard platformOf "x86_64-unknown-linux-gnu" == some "linux-x86_64"
#guard platformOf "aarch64-unknown-linux-gnu" == some "linux-arm64"
#guard platformOf "x86_64-w64-windows-gnu" == none
#guard binUrl "https://mochi.kirancodes.me/" 3 "linux-x86_64" == "https://mochi.kirancodes.me/dl/v3/mochi-linux-x86_64"
#guard versionUrl "http://127.0.0.1:9/" == "http://127.0.0.1:9/dl/version"
#guard parseVersion "3\n" == some 3
#guard parseVersion "300" == none
#guard parseVersion "<html>" == none
#guard publishedHash "ABC  mochi-linux-x86_64\n" == "abc"
#guard accept 3 "abc  f\n" "abc" "mochi protocol 3\n"
#guard !accept 4 "abc  f\n" "abc" "mochi protocol 3\n"
#guard !accept 3 "abd  f\n" "abc" "mochi protocol 3\n"
-- brute force over every pair of version bytes: a refusal means upgrade exactly when the
-- remote is newer, and a reply in another version byte exactly when that byte is newer
#guard (List.range 256).all fun s =>
  upgradeNeeded (respFor version (.fail (mismatchMsg version.toNat s))) == decide (version.toNat < s)
#guard (List.range 256).all fun c => (List.range 256).all fun s =>
  isUpgradeMsg c (mismatchMsg c s) == decide (c < s)
#guard (List.range 256).all fun v =>
  upgradeNeeded (v.toUInt8 :: C.resp.enc (.acts [])) == decide (version.toNat < v)
#guard !upgradeNeeded (encodeResp (.fail "no such workspace"))
#guard !upgradeNeeded (encodeResp (.fail malformed))

end Mochi.Remote
