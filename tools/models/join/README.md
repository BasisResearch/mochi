# Approval inheritance

A comparison is against the baseline and each immutable parent. For each
change the joining tree must retain the pin and a different current parent
must carry both the pin and the exact target node. Only numbered parents
are donors. A missing written declaration has no matching target. For an
auxiliary that disappears with its generator, compare the changed written
owner and the disappearance together. Emit the parent and owner for each
inherited change and send the remaining obligations through the ordinary
v2 gate. The publisher still rechecks the exact frontier.

Run TLC on Join.tla with Join.cfg. TLC 52a6ba2 explored 317 distinct
states, including an absent node, loss of a worker and a concurrent move.
Sound and Terminates passed, with bounded disruptions and weak fairness.
Join.lean uses the Veil transition system and proves provenance for an
arbitrary list of parents. Run it with lake env lean in the Veil package.
The executable check is characterized by
Mochi.Facts.Join.residual_empty_iff. Parent checkout and extraction of
declarations and approvals remain trusted inputs of the checker.
