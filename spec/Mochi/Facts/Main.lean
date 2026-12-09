import Mochi.Facts.Repo
import Mochi.Facts.Decls
import Mochi.Facts.Land
import Mochi.Facts.FromEnv
import Mochi.Facts.Fingerprint

/-!
# C17 in one place: the Lean facts and their laws

`docs/proof-plan-c17.md`. Importing this module checks that every theorem
C17 claims is proved, and `#print axioms` below that none of them rests on
anything but `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Mochi.Facts

/-! ## The statement hash means the statement -/

#print axioms exprHash_inj
#print axioms exprBytes_inj
#print axioms eFlat_inj
#print axioms mem_exprConsts
#print axioms constsOf_eq
#print axioms eFlatA_eq

/-! ## The queries are the relations they claim to be -/

#print axioms mem_uses
#print axioms mem_deps
#print axioms mem_axiomsOf
#print axioms hasSorry_iff
#print axioms mem_defs
#print axioms mem_sorries
#print axioms mem_dependents
#print axioms lastComp_refers
#print axioms mem_factsOf
#print axioms factsOf_axioms
#print axioms factsOf_sorry
#print axioms uses_congr_refs
#print axioms deps_congr_refs
#print axioms axiomsOf_congr_refs

/-! ## The extractor and its membership law -/

#print axioms extractB_mem
#print axioms leanExtract_submitInvariant
#print axioms submitInvariant_ofLanded
#print axioms facts_proofGate
#print axioms facts_pinned
#print axioms facts_axioms
#print axioms facts_noLoss
#print axioms facts_gate_logged

/-! ## On a Mochi store -/

#print axioms facts_eq_f_log
#print axioms facts_twin
#print axioms mem_obligationsOf
#print axioms obligations_sorry
#print axioms gateFor_ok_iff

/-! ## The gate on a landing -/

#print axioms gateVerdict_eq
#print axioms gateVerdict_ran
#print axioms gateVerdict_exact
#print axioms verdict_ok_iff
#print axioms flagged_iff
#print axioms mem_verdict_pinned
#print axioms mem_verdict_axioms
#print axioms mem_verdict_lost
#print axioms not_flagged_of_off
#print axioms not_flagged_of_not_ran
#print axioms verdict_is_spec_gate
#print axioms gateVerdictAt_report
#print axioms gateVerdictAt_exact
#print axioms verdictAt_is_spec_gate
#print axioms verdictAt_flagged_iff
#print axioms parseFactsFile_render
#print axioms parseCache_render
#print axioms mem_pol_pinned
#print axioms pol_approved
#print axioms gateSources_fst
#print axioms gateSources_snd

/-! ## Incremental extraction -/

#print axioms reuse_sound
#print axioms incrRaw_eq
#print axioms incrFrom_eq
#print axioms incrRaw_honest
#print axioms ifaceIx_get
#print axioms ModCache.freshIx_eq
#print axioms depsOfDeclsIx_eq
#print axioms ifaceAt_append
#print axioms ixAppend_get
#print axioms ModCache.freshIx_of
#print axioms depsOfDeclsIx_of

/-! ## Statement fingerprints -/

#print axioms Fp.unflagged_same
#print axioms Fp.flag_symm
#print axioms Fp.fp_eq_of_unflagged
#print axioms Fp.mem_changedSet
#print axioms Fp.flagged_complete
#print axioms Fp.flagged_exact
#print axioms mem_withFp_pinned
#print axioms withFp_rest
#print axioms withFp_flagged
#print axioms parseWsFacts_render
#print axioms parseWsFacts_plain

/-! ## C14 P5: declaration-level read sets -/

#print axioms factStale_iff
#print axioms declFlagsE_ok
#print axioms mem_declWrites
#print axioms mem_declWritesIn
#print axioms declWritesIx_eq
#print axioms thm_proof_not_write
#print axioms mem_declReads
#print axioms mem_declReads_uses
#print axioms declKey_inj

/-! ## One constant, as the facts read it -/

#print axioms ofConstWith_written
#print axioms ofGeneratedWith_written
#print axioms ofImportedWith_written
#print axioms refsOf_eq
#print axioms mem_refs_ofConstWith

/-! ## The elaboration order is checked, not trusted -/

#print axioms ordered_sound
#print axioms ordered_mem

end Mochi.Facts
