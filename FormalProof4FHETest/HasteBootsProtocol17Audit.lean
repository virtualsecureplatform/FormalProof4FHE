module
import all FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity

/-! Axiom audit for HasteBoots Protocol 17 (`--v17` / `--wired`):
1. Non-commutative binary strict-inequality prefix-sum matrix identity (`prefixGt_matrix_identity`),
2. Virtual prefix-accumulator exactness & padded-round vanishing (`prefixAcc_chain_unique_and_padded_vanish`),
3. Compacted Role-0 slot injectivity (`19 * K` tables, `60 * K` rows, constant `7` `BatchFold` stages),
4. Classical-128 & Post-Quantum QROM PQ-128 (`E_6` + `SHAKE256-512`, `pow_bits = 0`) bounds,
5. Dependent multi-gate `WiredProgram` DAG soundness (`wiredDag_eval_sound` & `ExpectedWorkSecurity`),
6. Auditorus §3 cryptographic `vFHE` soundness (`vfhe_soundness_measure_union_bound` &
   `protocol17_vfhe_zeroHeuristic_soundness` with `ε_relax = 0`). -/

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixGt_matrix_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixGt_matrix_identity

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixAcc_chain_unique_and_padded_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixAcc_chain_unique_and_padded_vanish

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.role0PrefixWitnessSlot_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.role0PrefixWitnessSlot_injective

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_witness_row_and_stage_reduction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_witness_row_and_stage_reduction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17RbrError_le_protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17RbrError_le_protocol16

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17ClassicalRbrError_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17ClassicalRbrError_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17Pq128RbrError_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17Pq128RbrError_bounds

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_cms_qrom_security_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_cms_qrom_security_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixBatchFold_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixBatchFold_support

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.WiredExtraction.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.WiredExtraction.correct

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_batch_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_batch_of_extraction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.wired_acceptance_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.wired_acceptance_reduction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_wired_of_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_wired_of_batch

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_falseAcceptance_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_falseAcceptance_of_extraction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_adaptive_qrom_bcs_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_pq128_adaptive_qrom_bcs_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.wiredDag_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.wiredDag_eval_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17Wired_expectedWorkSecurity_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17Wired_expectedWorkSecurity_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.vfhe_soundness_measure_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.vfhe_soundness_measure_union_bound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_vfhe_zeroHeuristic_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.protocol17_vfhe_zeroHeuristic_soundness
