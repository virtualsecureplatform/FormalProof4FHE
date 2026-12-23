module
import all FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples

/-! Axiom audit for **HasteBoots Protocol 18 (`--v18`)** & First-Principles PIOP proofs:
1. First-principles sparse `BatchFold` soundness (`batchFold_powerBatch_roots_le`,
   `batchFold_sumcheck_round_roots_le`, `batchFold_total_rbr_from_roots`),
2. First-principles Celer-GKR / Plaintext-RHS Multiplicative-GKR soundness
   (`celerGkr_multiset_membership`, `celerGkr_schwartzZippel_roots_le`),
3. Protocol-18 `[half | round | gate | poly]` hypercube gate-stacking algebraic identities
   (`roundOuterGateStack_preserves_halfDup`, `roundOuterGateStack_preserves_paddedZeroTail`,
    `hypercubeTauExpand_exact`, `protocol18_constant_table_and_row_count`),
4. Protocol-18 `K = 16` (`num_vars = 22`) & `K = 32` (`num_vars = 23`) Classical-128 &
   Post-Quantum QROM PQ-128 (`E_6`, `SHAKE256-512`, `pow_bits = 0`) bounds,
5. General-LUT `GeneralWiredDag` soundness & concrete byte-level transcript + `vFHE` bridge. -/

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.batchFold_powerBatch_roots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.batchFold_powerBatch_roots_le

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.batchFold_sumcheck_round_roots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.batchFold_sumcheck_round_roots_le

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.batchFold_total_rbr_from_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.batchFold_total_rbr_from_roots

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.celerGkr_multiset_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.celerGkr_multiset_membership

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.celerGkr_schwartzZippel_roots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.celerGkr_schwartzZippel_roots_le

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.roundOuterGateStack_preserves_halfDup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.roundOuterGateStack_preserves_halfDup

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.roundOuterGateStack_preserves_paddedZeroTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.roundOuterGateStack_preserves_paddedZeroTail

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.hypercubeTauExpand_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.hypercubeTauExpand_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_constant_table_and_row_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_constant_table_and_row_count

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_hypercube_schedules_valid_and_match_rust' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_hypercube_schedules_valid_and_match_rust

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_classical_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_classical_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_pq128_rbr_266' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_pq128_rbr_266

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_pq128_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_pq128_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.generalWiredDag_eval_sound' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.generalWiredDag_eval_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_concrete_transcript_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_concrete_transcript_bridge

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.nonProgrammable_tfhe_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.nonProgrammable_tfhe_extraction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.nonProgrammable_fixed_world_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.nonProgrammable_fixed_world_invariance

/-- info: 'FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_nprom_and_npqrom_vfhe_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol18HypercubeAndFirstPrinciples.protocol18_nprom_and_npqrom_vfhe_summary
