import Mochi.Facts.Repo
import Mochi.Forge.Json

/-!
# The elaborated-facts gate on a landing (C17)

`Spec/Facts.lean` states the proof gate as a predicate on the facts of `main`
before a landing and after it: P1 a pinned theorem keeps its elaborated
statement, P2 no declaration gains an axiom (`sorryAx` included), P3 a
theorem proved without `sorryAx` stays one. `Forge/Facts.lean` turns it into
a report whose three lists are exactly the counterexamples
(`gateReport_ok_iff`). This file is what a landing needs to run that report:
the facts as a file the store carries, the policy as a file, and the verdict.

Nothing here imports Lean. The facts are *derived data* (G7,
`facts_eq_f_log`): `leanfacts` elaborates and writes them, `mochi land` reads
them. So the gate runs inside the proved core of `mochi land` without `mochi`
linking the elaborator.

* `.mochi/facts` and `ws/WS/.mochi/facts` are a `FactsFile`: the facts and
  the change they were written at. `parseFactsFile_render` is the round trip.
* `.mochi/pinned` is the policy: `pin NAME` and `approve NAME` lines.
* `gateVerdict` is the report plus **how much it is worth**: a landing's
  after-facts are the workspace's, and `main`'s content after the landing is
  the workspace's content only when the landing merged nothing and the
  workspace was checked out from the `main` the facts describe. `How` says
  which case it is, and `mochi land` prints it, so the gate is either exact
  or says it is not. `leanfacts gate` recomputes it exactly from the store,
  where both views are available (`gateSources`).

Landing never blocks (G5): the verdict is a flag, like `stale` and
`conflicted`.
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.LeanFacts Mochi.Forge Mochi.Forge.Json

/-! ## The facts as a file -/

def declCodec : Codec LeanFacts.Decl :=
  Codec.iso
    (Codec.prod Codec.string (Codec.prod Codec.string (Codec.prod (Codec.list Codec.string)
      (Codec.prod (Codec.list Codec.string) Codec.bool))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩)
    (fun d => (d.name, d.stmtHash, d.uses, d.axioms, d.isTheorem)) (fun _ => rfl)

/-- The facts of a view, and the change `main` ended at when they were
written (the workspace's base, for a workspace's facts). -/
structure FactsFile where
  at? : ChangeId
  facts : LeanFacts.Facts
  deriving DecidableEq

def factsFileCodec : Codec FactsFile :=
  Codec.iso (Codec.prod Codec.nat (Codec.list declCodec))
    (fun x => ⟨x.1, x.2⟩) (fun f => (f.at?, f.facts)) (fun _ => rfl)

def renderFactsFile (f : FactsFile) : Bytes := factsFileCodec.enc f

def parseFactsFile (b : Bytes) : Option FactsFile := factsFileCodec.decode b

theorem parseFactsFile_render (f : FactsFile) : parseFactsFile (renderFactsFile f) = some f :=
  factsFileCodec.decode_encode f

/-- A facts file names its declarations once; `leanfacts` writes the facts of
one Lean program, which is `Keyed`. -/
def FactsFile.names (f : FactsFile) : List String := f.facts.map (·.name)

/-! ## The incremental cache as a file

So that the modules an edit did not touch are not re-elaborated by the *next*
process either. `Facts/Incr.lean` proves the reuse rule sound for any honest
cache; this is how one survives between runs. -/

def kindCodec : Codec Kind :=
  Codec.iso Codec.nat
    (fun n => if n = 0 then .ax else if n = 1 then .thm else if n = 2 then .defn else .other)
    (fun k => match k with | .ax => 0 | .thm => 1 | .defn => 2 | .other => 3)
    (fun k => by cases k <;> rfl)

def rawDeclCodec : Codec RawDecl :=
  Codec.iso
    (Codec.prod Codec.string (Codec.prod kindCodec (Codec.prod Codec.string
      (Codec.prod (Codec.option Codec.string) (Codec.prod (Codec.list Codec.string)
        (Codec.prod (Codec.list Codec.string) (Codec.prod Codec.bool
          (Codec.prod Codec.nat Codec.nat))))))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2⟩)
    (fun d => (d.name, d.kind, d.stmt, d.value, d.refs, d.file, d.written, d.line, d.endLine))
    (fun _ => rfl)

def ifaceCodec : Codec (String × Option String) := Codec.prod Codec.string (Codec.option Codec.string)

def modCacheCodec : Codec ModCache :=
  Codec.iso
    (Codec.prod (Codec.list Codec.string) (Codec.prod Codec.bytes
      (Codec.prod (Codec.list rawDeclCodec)
        (Codec.list (Codec.prod Codec.string (Codec.option ifaceCodec))))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩)
    (fun c => (c.path, c.src, c.decls, c.deps)) (fun _ => rfl)

def cacheCodec : Codec Cache := Codec.list modCacheCodec

def renderCache (c : Cache) : Bytes := cacheCodec.enc c

def parseCache (b : Bytes) : Option Cache := cacheCodec.decode b

theorem parseCache_render (c : Cache) : parseCache (renderCache c) = some c :=
  cacheCodec.decode_encode c

/-! ## The policy as a file -/

/-- `.mochi/pinned`: `pin NAME` pins a statement (P1), `approve NAME` allows
that declaration to change or lose its proof. Any other line is ignored, so
`#` comments and blanks are fine. -/
structure PolicyFile where
  pinned : List String := []
  approved : List String := []
  deriving DecidableEq

def parsePolicy (b : Bytes) : PolicyFile :=
  (splitLines b).foldl (fun pf line =>
    match (Search.words line).map Search.decode with
    | ["pin", n] => { pf with pinned := pf.pinned ++ [n] }
    | ["approve", n] => { pf with approved := pf.approved ++ [n] }
    | _ => pf) {}

def PolicyFile.pol (pf : PolicyFile) : Policy := ⟨pf.pinned, fun n => n ∈ pf.approved⟩

instance (pf : PolicyFile) : DecidablePred pf.pol.approved :=
  fun n => inferInstanceAs (Decidable (n ∈ pf.approved))

/-- The gate is configured. With nothing pinned and nothing approved, P1 and
the approvals are vacuous, so `mochi land` says the gate is off rather than
reporting a vacuous pass. -/
def PolicyFile.on (pf : PolicyFile) : Bool := !pf.pinned.isEmpty || !pf.approved.isEmpty

theorem mem_pol_pinned {pf : PolicyFile} {n : String} : n ∈ pf.pol.pinned ↔ n ∈ pf.pinned := Iff.rfl

theorem pol_approved {pf : PolicyFile} {n : String} : pf.pol.approved n ↔ n ∈ pf.approved := Iff.rfl

/-! ## The verdict -/

/-- What a verdict is worth. -/
inductive How where
  /-- No policy: nothing pinned, nothing approved. -/
  | off
  /-- The policy is there but a facts file is missing or will not decode. -/
  | missing
  /-- `.mochi/facts` describes a different `main`: it was written at `at?`,
  the landing started from `tip`. -/
  | staleFacts (at? : ChangeId) (tip : Option ChangeId)
  /-- The workspace's facts describe a different base. -/
  | otherBase (at? : ChangeId) (base : Option ChangeId)
  /-- The landing merged something, so `main`'s content after it is not the
  workspace's content and the after-facts are only an approximation.
  `leanfacts gate` recomputes the verdict exactly. -/
  | merged
  /-- The before-facts are `main`'s and the after-facts are the landed
  content's: the report is the spec's gate at this landing. -/
  | exact
  deriving DecidableEq

def How.name : How → String
  | .off => "off" | .missing => "missing" | .staleFacts .. => "stale-facts"
  | .otherBase .. => "other-base" | .merged => "merged" | .exact => "exact"

/-- `exact` and `merged` are the cases where the report is computed; the rest
report nothing. -/
def How.ran : How → Bool
  | .exact | .merged => true
  | _ => false

structure Verdict where
  how : How
  report : GateReport
  deriving DecidableEq

/-- The gate's verdict for a landing: the policy, the two facts files, the
`main` tip the landing started from, the workspace's base, and the landing's
flags. -/
def gateVerdict (pf : PolicyFile) (before after : Option FactsFile) (tip base : Option ChangeId)
    (flags : List Flag) : Verdict :=
  if !pf.on then ⟨.off, ⟨[], [], []⟩⟩ else
  match before, after with
  | some b, some a =>
    if some b.at? ≠ tip then ⟨.staleFacts b.at? tip, ⟨[], [], []⟩⟩
    else if some a.at? ≠ base then ⟨.otherBase a.at? base, ⟨[], [], []⟩⟩
    else
      let how : How := if flags == [Flag.clean] then .exact else .merged
      ⟨how, gateReport pf.pol b.facts a.facts⟩
  | _, _ => ⟨.missing, ⟨[], [], []⟩⟩

/-- The landing broke the gate. -/
def Verdict.flagged (v : Verdict) : Bool := v.how.ran && !v.report.ok

/-- The verdict's fields, for JSON and the event log. -/
def Verdict.fields (v : Verdict) : List (String × J) :=
  [("how", .str v.how.name),
   ("ok", .bool (!v.flagged)),
   ("pinned_changed", .arr (v.report.pinned.map .str)),
   ("new_axioms", .arr (v.report.axioms.map fun (n, ax) =>
      .obj [("decl", .str n), ("axiom", .str ax)])),
   ("theorems_lost", .arr (v.report.lost.map .str))]

/-- The verdict as lines of text. -/
def Verdict.lines (v : Verdict) : List String :=
  match v.how with
  | .off => []
  | .missing => ["gate: not checked (no facts; run `leanfacts facts`)"]
  | .staleFacts at? tip =>
    [s!"gate: not checked (.mochi/facts is for change {at?}, this landing started from " ++
      (match tip with | some t => s!"{t})" | none => "the empty main)")]
  | .otherBase at? base =>
    [s!"gate: not checked (the workspace's facts are for base {at?}, it landed on " ++
      (match base with | some b => s!"{b})" | none => "the head)")]
  | .merged | .exact =>
    let head := if v.report.ok then s!"gate: pass ({v.how.name})"
      else s!"gate: REFUSED by policy ({v.how.name}); the landing is flagged, not blocked"
    head :: (v.report.pinned.map fun n => s!"gate: pinned statement changed: {n}") ++
      (v.report.axioms.map fun (n, ax) => s!"gate: new axiom in {n}: {ax}") ++
      (v.report.lost.map fun n => s!"gate: theorem lost: {n}")

/-- The verdict for a landing computed from the store itself, where both
views are available (`leanfacts gate`): the before-facts are `main`'s without
the landing and the after-facts are the head's, so it is exact whatever the
landing merged. -/
def gateVerdictAt (pf : PolicyFile) (before after : LeanFacts.Facts) : Verdict :=
  if !pf.on then ⟨.off, ⟨[], [], []⟩⟩ else ⟨.exact, gateReport pf.pol before after⟩

/-! ## What the verdict means -/

section Spec

variable {pf : PolicyFile} {b a : FactsFile} {tip base : Option ChangeId} {flags : List Flag}

/-- The verdict when the gate is configured and both facts files describe the
repositories the landing goes between. -/
theorem gateVerdict_eq (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base) :
    gateVerdict pf (some b) (some a) tip base flags =
      ⟨if flags == [Flag.clean] then .exact else .merged, gateReport pf.pol b.facts a.facts⟩ := by
  unfold gateVerdict
  simp only [hon, Bool.not_true, Bool.false_eq_true, ite_false, htip, hbase, ne_eq,
    not_true_eq_false]

theorem gateVerdict_ran (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base) :
    (gateVerdict pf (some b) (some a) tip base flags).how.ran = true := by
  rw [gateVerdict_eq hon htip hbase]
  split <;> rfl

theorem gateVerdict_report (hon : pf.on = true) (htip : some b.at? = tip)
    (hbase : some a.at? = base) :
    (gateVerdict pf (some b) (some a) tip base flags).report = gateReport pf.pol b.facts a.facts := by
  rw [gateVerdict_eq hon htip hbase]

/-- The verdict is `exact` exactly when the landing merged nothing. -/
theorem gateVerdict_exact (hon : pf.on = true) (htip : some b.at? = tip)
    (hbase : some a.at? = base) (hcl : flags = [Flag.clean]) :
    (gateVerdict pf (some b) (some a) tip base flags).how = How.exact := by
  rw [gateVerdict_eq hon htip hbase, hcl]
  rfl

/-- **The report is empty exactly when the gate holds.** -/
theorem verdict_ok_iff (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base) :
    (gateVerdict pf (some b) (some a) tip base flags).report.ok = true ↔
      ProofGate pf.pol b.facts a.facts := by
  rw [gateVerdict_report hon htip hbase]
  exact gateReport_ok_iff

/-- So a landing is flagged exactly when the gate does not hold. -/
theorem flagged_iff (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base) :
    (gateVerdict pf (some b) (some a) tip base flags).flagged = true ↔
      ¬ ProofGate pf.pol b.facts a.facts := by
  unfold Verdict.flagged
  rw [gateVerdict_ran hon htip hbase, Bool.true_and, Bool.not_eq_true',
    ← Bool.not_eq_true, ← verdict_ok_iff hon htip hbase]

/-- **P1**: a name in `pinned_changed` is a pinned statement that changed
without an approval, and every such name is there. -/
theorem mem_verdict_pinned (hon : pf.on = true) (htip : some b.at? = tip)
    (hbase : some a.at? = base) {n : String} :
    n ∈ (gateVerdict pf (some b) (some a) tip base flags).report.pinned ↔
      n ∈ pf.pinned ∧ (∃ d ∈ b.facts, d.name = n ∧
        ¬ ∃ d' ∈ a.facts, d'.name = n ∧ d'.stmtHash = d.stmtHash) ∧ n ∉ pf.approved := by
  rw [gateVerdict_report hon htip hbase]
  exact mem_pinnedViolations

/-- **P2**: a pair in `new_axioms` is a declaration that gained that axiom,
it is not one of the standard three, and it is unapproved. -/
theorem mem_verdict_axioms (hon : pf.on = true) (htip : some b.at? = tip)
    (hbase : some a.at? = base) {n ax : String} :
    (n, ax) ∈ (gateVerdict pf (some b) (some a) tip base flags).report.axioms ↔
      ∃ d' ∈ a.facts, d'.name = n ∧ ax ∈ d'.axioms ∧
        ¬ (∃ d ∈ b.facts, d.name = n ∧ ax ∈ d.axioms) ∧
        ¬ (ax ∈ stdAxioms ∧ ax ≠ LeanFacts.sorryAx) ∧ n ∉ pf.approved := by
  rw [gateVerdict_report hon htip hbase]
  exact mem_axiomViolations

/-- **P3**: a name in `theorems_lost` was a theorem proved without `sorryAx`
and is not one after, unapproved. -/
theorem mem_verdict_lost (hon : pf.on = true) (htip : some b.at? = tip)
    (hbase : some a.at? = base) {n : String} :
    n ∈ (gateVerdict pf (some b) (some a) tip base flags).report.lost ↔
      ∃ d ∈ b.facts, d.name = n ∧ d.isTheorem = true ∧ LeanFacts.sorryAx ∉ d.axioms ∧
        ¬ (∃ d' ∈ a.facts, d'.name = n ∧ d'.isTheorem = true ∧
          LeanFacts.sorryAx ∉ d'.axioms) ∧ n ∉ pf.approved := by
  rw [gateVerdict_report hon htip hbase]
  exact mem_lossViolations

/-- An unconfigured gate flags nothing, whatever the facts say. -/
theorem not_flagged_of_off {before after : Option FactsFile} (hoff : pf.on = false) :
    (gateVerdict pf before after tip base flags).flagged = false := by
  unfold gateVerdict Verdict.flagged
  simp only [hoff, Bool.not_false, ite_true]
  rfl

/-- A verdict that did not run flags nothing. -/
theorem not_flagged_of_not_ran {before after : Option FactsFile}
    (h : (gateVerdict pf before after tip base flags).how.ran = false) :
    (gateVerdict pf before after tip base flags).flagged = false := by
  unfold Verdict.flagged; rw [h]; rfl

end Spec

/-- **The verdict is the specification's gate**, when the facts files hold the
facts of the two repositories a landing goes between. `leanfacts` is trusted
to write facts that satisfy the hypotheses (`docs/TCB.md`); `facts_eq_f_log`
is why any agent can recompute and check them. -/
theorem verdict_is_spec_gate {R : Registry} (S : Src R) (E : Oracle) (pf : PolicyFile)
    {b a : FactsFile} {tip base : Option ChangeId} {flags : List Flag}
    (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base)
    {r r' : Repo R} (hb : b.facts = leanExtract S E r) (ha : a.facts = leanExtract S E r') :
    (gateVerdict pf (some b) (some a) tip base flags).report.ok = true ↔
      gate (leanExtract S E) pf.pol r r' := by
  rw [verdict_ok_iff hon htip hbase, hb, ha]
  rfl

/-! ## The exact verdict -/

theorem gateVerdictAt_report {pf : PolicyFile} (hon : pf.on = true)
    (before after : LeanFacts.Facts) :
    (gateVerdictAt pf before after).report = gateReport pf.pol before after := by
  unfold gateVerdictAt
  simp only [hon, Bool.not_true, Bool.false_eq_true, ite_false]

theorem gateVerdictAt_exact {pf : PolicyFile} (hon : pf.on = true)
    (before after : LeanFacts.Facts) : (gateVerdictAt pf before after).how = How.exact := by
  unfold gateVerdictAt
  simp only [hon, Bool.not_true, Bool.false_eq_true, ite_false]

/-- **The exact verdict is the specification's gate** at the landing, given
facts of the two views (`leanfacts` is trusted to elaborate them, and
`facts_eq_f_log` is why they can be rechecked). -/
theorem verdictAt_is_spec_gate {R : Registry} (S : Src R) (E : Oracle) (pf : PolicyFile)
    (hon : pf.on = true) {before after : LeanFacts.Facts} {r r' : Repo R}
    (hb : before = leanExtract S E r) (ha : after = leanExtract S E r') :
    (gateVerdictAt pf before after).report.ok = true ↔ gate (leanExtract S E) pf.pol r r' := by
  rw [gateVerdictAt_report hon, gateReport_ok_iff, hb, ha]
  rfl

theorem verdictAt_flagged_iff {pf : PolicyFile} (hon : pf.on = true)
    (before after : LeanFacts.Facts) :
    (gateVerdictAt pf before after).flagged = true ↔ ¬ ProofGate pf.pol before after := by
  unfold Verdict.flagged
  rw [gateVerdictAt_exact hon]
  show (!(gateVerdictAt pf before after).report.ok) = true ↔ _
  rw [Bool.not_eq_true', gateVerdictAt_report hon, ← Bool.not_eq_true, gateReport_ok_iff]

/-! ## Statement fingerprints (`leanfacts statements`)

The facts compare a pinned statement's elaborated type. The fingerprint check
(`Facts/Fingerprint.lean`) compares what the statement means: its type and
every definition it can unfold, transitively. `leanfacts statements WS` writes
the pinned names whose fingerprint changed to `WS/.mochi/statements`, at the
workspace's base; the landing adds them to P1. Adding is all it can do: a
verdict with the fingerprint flags is never weaker than without them. -/

/-- The pinned statements whose meaning may have changed (`Fp.flagged`,
approved names left out), at the workspace's base. `leanfacts statements`
writes it after the workspace's facts in `WS/.mochi/facts`, so it travels
where the facts do, the remote protocol included, unchanged. -/
structure FpFile where
  at? : ChangeId
  changed : List String
  deriving DecidableEq

def fpFileCodec : Codec FpFile :=
  Codec.iso (Codec.prod Codec.nat (Codec.list Codec.string))
    (fun x => ⟨x.1, x.2⟩) (fun f => (f.at?, f.changed)) (fun _ => rfl)

def renderFpFile (f : FpFile) : Bytes := fpFileCodec.enc f

def parseFpFile (b : Bytes) : Option FpFile := fpFileCodec.decode b

theorem parseFpFile_render (f : FpFile) : parseFpFile (renderFpFile f) = some f :=
  fpFileCodec.decode_encode f

/-- A workspace's facts file, and the fingerprint verdict after it when there
is one. Anything else after the facts, and the facts are not read. -/
def parseWsFacts (b : Bytes) : Option FactsFile × Option FpFile :=
  match factsFileCodec.dec b with
  | some (f, r) =>
    match parseFpFile r with
    | some fp => (some f, some fp)
    | none => if r = [] then (some f, none) else (none, none)
  | none => (none, none)

def renderWsFacts (f : FactsFile) (fp : FpFile) : Bytes := renderFactsFile f ++ renderFpFile fp

theorem parseWsFacts_render (f : FactsFile) (fp : FpFile) :
    parseWsFacts (renderWsFacts f fp) = (some f, some fp) := by
  unfold parseWsFacts renderWsFacts renderFactsFile
  rw [factsFileCodec.dec_enc]
  simp only [parseFpFile_render]

/-- A facts file without a verdict reads as before. -/
theorem parseWsFacts_plain (f : FactsFile) : parseWsFacts (renderFactsFile f) = (some f, none) := by
  unfold parseWsFacts renderFactsFile
  have h := factsFileCodec.dec_enc f []
  rw [List.append_nil] at h
  rw [h]
  have h0 : parseFpFile [] = none := rfl
  simp only [h0]; rfl

/-- Whether the fingerprint file speaks for this landing: the verdict ran,
and the file is for the base the workspace landed from. -/
def fpApplies (v : Verdict) (fp : Option FpFile) (base : Option ChangeId) : Option FpFile :=
  match fp with
  | some f => if v.how.ran && decide (some f.at? = base) then some f else none
  | none => none

/-- The verdict with the fingerprint flags added to P1. -/
def withFp (v : Verdict) (fp : Option FpFile) (base : Option ChangeId) : Verdict :=
  match fpApplies v fp base with
  | some f => ⟨v.how, { v.report with
      pinned := v.report.pinned ++ f.changed.filter (fun n => decide (n ∉ v.report.pinned)) }⟩
  | none => v

theorem fpApplies_some {v : Verdict} {fp : Option FpFile} {base : Option ChangeId} {f : FpFile} :
    fpApplies v fp base = some f ↔ fp = some f ∧ v.how.ran = true ∧ some f.at? = base := by
  unfold fpApplies
  cases fp with
  | none => simp
  | some g =>
    cases hr : v.how.ran <;> by_cases hb : some g.at? = base <;> simp [hb]
    all_goals (intro e; subst e; exact hb)

/-- **P1 with fingerprints**: a name the verdict reports as a changed pinned
statement is one the facts report, or one the fingerprint file for this
landing names; every such name is reported. -/
theorem mem_withFp_pinned {v : Verdict} {fp : Option FpFile} {base : Option ChangeId}
    {n : String} :
    n ∈ (withFp v fp base).report.pinned ↔
      n ∈ v.report.pinned ∨
        ∃ f, fp = some f ∧ v.how.ran = true ∧ some f.at? = base ∧ n ∈ f.changed := by
  unfold withFp
  cases h : fpApplies v fp base with
  | none =>
    simp only
    constructor
    · exact Or.inl
    · rintro (hn | ⟨f, hf, hr, hb, _⟩)
      · exact hn
      · rw [fpApplies_some.mpr ⟨hf, hr, hb⟩] at h; cases h
  | some f =>
    obtain ⟨hf, hr, hb⟩ := fpApplies_some.mp h
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (hn | ⟨hn, _⟩)
      · exact Or.inl hn
      · exact Or.inr ⟨f, hf, hr, hb, hn⟩
    · rintro (hn | ⟨g, hg, _, _, hn⟩)
      · exact Or.inl hn
      · rw [hf] at hg; cases hg
        by_cases hm : n ∈ v.report.pinned
        · exact Or.inl hm
        · exact Or.inr ⟨hn, hm⟩

/-- The fingerprints add to P1 only: the other properties and how the verdict
was reached are unchanged. -/
theorem withFp_rest (v : Verdict) (fp : Option FpFile) (base : Option ChangeId) :
    (withFp v fp base).how = v.how ∧ (withFp v fp base).report.axioms = v.report.axioms ∧
      (withFp v fp base).report.lost = v.report.lost := by
  unfold withFp; cases fpApplies v fp base <;> exact ⟨rfl, rfl, rfl⟩

/-- **Never weaker**: a landing the facts flag stays flagged. -/
theorem withFp_flagged {v : Verdict} (fp : Option FpFile) (base : Option ChangeId)
    (h : v.flagged = true) : (withFp v fp base).flagged = true := by
  unfold Verdict.flagged GateReport.ok at *
  obtain ⟨hh, ha, hl⟩ := withFp_rest v fp base
  rw [hh, ha, hl]
  have hp : ∀ n, n ∈ v.report.pinned → n ∈ (withFp v fp base).report.pinned :=
    fun n hn => mem_withFp_pinned.mpr (Or.inl hn)
  revert h
  cases v.how.ran <;> simp only [Bool.false_and, Bool.true_and, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.isEmpty_eq_false_iff, imp_self, Bool.false_eq_true]
  rintro (((hne | hne) | hne))
  · left; left
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.ne_nil_of_mem (hp n hn)
  · left; right; exact hne
  · right; exact hne

/-! ## The sources a gate needs

`leanfacts gate` computes the verdict exactly: both views are in the store,
so it elaborates the Lean files of `main` without the last landing and of the
head. -/

/-- The Lean files of the two views a landing goes between: `main` without the
landing, and the head. -/
def gateSources (st : Fast.FState) (prev : ChangeId) :
    List (List String × Bytes) × List (List String × Bytes) :=
  (leanSrc (Search.fastSource st (st.changeView prev)),
   leanSrc (Search.fastSource st st.headView))

theorem gateSources_fst (st : Fast.FState) (prev : ChangeId) :
    (gateSources st prev).1 = leanSrc (Search.fastSource st (st.changeView prev)) := rfl

theorem gateSources_snd (st : Fast.FState) (prev : ChangeId) :
    (gateSources st prev).2 = leanSrc (Search.fastSource st st.headView) := rfl

end Mochi.Facts
