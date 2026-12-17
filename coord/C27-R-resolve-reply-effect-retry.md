# Resolve reply matches this attempt (B)

codex-s4p2, 2026-12-17. Kiran approved exactly this policy on
C27-D-resolve-reply-effect-retry. The dated scope is recorded in spec/pinned.
A's outer refusal guard landed first, as change 1841. B is based on that
landed change and publishes only the separately approved reply policy.

Successful JSON resolves derive committed/change/wrote/removed from their
actual Plan. A replay says committed:false, change:null and names its earlier
landing as replayed_change. It still acknowledges the old landing by writing
base/reads metadata, and those exact full paths appear in wrote. Fresh commits
name the new batch's last landed record and have replayed_change:null.
Refusal replies, text output and non-resolve commands are exact old Plans.
All other JSON fields retain their original values and relative order.

The new ResolveReplyEffect module proves claim_eq and readOut_outJ, then
resolve_reply_agrees for EVERY parsed JSON object actually emitted by a
successful resolve, including retries. It needs no assumption that a claim is
true, no loaded-state hypothesis and no retry exclusion. The claim is computed
from the effect, and its serialized UTF-8 JSON is decoded by the proved parser.
landed_enc connects change extraction to actual batch records. prior_landed
and prior_landedU prove recognized historical ids belong to main;
replay_historical retains that id separately.

annotate_effectOnly preserves the complete store/workspace/event action
sequence and bytes (directories too). annotate_non_success, annotate_human
and annotate_other preserve all other complete Plans. retained_report
preserves every unapproved JSON field in order. annotate_idempotent retains
the historical id when policies compose. resolve_refusal_no_effect composes
A and B without a batch-presence hypothesis. Every old theorem statement,
Spec definition and the old planners/replyTail are unchanged.

ResolveReplyEffectPacked uses a tag/path-only shadow; shadow_claim and
packed_eq prove equality with the loaded policy. Only stdout JSON is parsed;
file, event and store byte arrays are retained without expansion. The daemon
applies the annotation once at each actual commit boundary/fallback, leaving
the existing memo encoder and planning functions unchanged.

Validation and publication evidence are recorded on the implementation item.

Final publication follows A change 1841. This numbered workspace contains that landed guard and only B on top. The old statement/Spec/approved/meaning audit is exact with all deltas empty;54 owned lemmas use only standard axioms. Native/default, no_sorry_text0, TCB and board pass;39 pure checks and12 compiled fresh/replay routes, zero mismatches. Full runtime: fuzz regressions: 29 passed, 1 still failing as expected, 0 failed.
