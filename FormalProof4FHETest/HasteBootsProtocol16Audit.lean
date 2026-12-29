module
import all FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity

/-! Axiom audit for HasteBoots Protocol 16 (`--v16`):
Virtual-CMux & Virtual-Input witness table elimination, Width-1 (`k_0 = 0`) LiftWHIR & Plain WHIR
column openings, Cross-Gate Fused Multiplicative-GKR + 3-Challenge Shared-Key Folded Hadamard/Product,
Numerical PQ128 bounds (`GoldilocksExtension6` + `SHAKE256-512`, `pow_bits = 0`),
and Classical-ROM 256-bit Shorter-Digest (`Digest256`) security + quantum BHT boundary. -/

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.virtualCmux_equations_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.virtualCmux_equations_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.virtualCmux_chain_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.virtualCmux_chain_unique

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.role0VirtualWitnessSlot_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.role0VirtualWitnessSlot_injective

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.role2VirtualWitnessSlot_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.role2VirtualWitnessSlot_injective

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.unitCol_all_schedules_valid_and_dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.unitCol_all_schedules_valid_and_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.unitCol_queries_match_rust_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.unitCol_queries_match_rust_schedule

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.halfOuterStack_preserves_halfDup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.halfOuterStack_preserves_halfDup

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.epsSharedKeyFold3_le_pow162' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.epsSharedKeyFold3_le_pow162

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.epsSharedKeyFold6_le_pow324' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.epsSharedKeyFold6_le_pow324

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_B4_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_B4_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_B8_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_B8_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_B2_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_B2_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_expectedWorkSecurity_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_expectedWorkSecurity_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_expectedWorkSecurity_knowledge_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_expectedWorkSecurity_knowledge_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_PQ128_B4_rbr_270' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_PQ128_B4_rbr_270

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_PQ128_B8_rbr_266' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_PQ128_B8_rbr_266

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_PQ128_B2_rbr_270' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16FusedBatch_PQ128_B2_rbr_270

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_cms_qrom_security_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_cms_qrom_security_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.sharedKeyFold_bad_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.sharedKeyFold_bad_transition

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.pq128Bcs_tree_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.pq128Bcs_tree_budget

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.pq128_whir_domain_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.pq128_whir_domain_bound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.bcsExtractionError_le_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.bcsExtractionError_le_profile

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.keySwitchBatchFold_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.keySwitchBatchFold_support

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_falseAcceptance_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_falseAcceptance_of_extraction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_power_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_power_transition

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_acceptance_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_acceptance_error

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.bcsExtractionError_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.bcsExtractionError_uniform

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_adaptive_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_adaptive_error

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_two_challenges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_two_challenges

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_projective_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.batchFold_projective_transition

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.pq128Bcs_feasible_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.pq128Bcs_feasible_split

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_adaptive_qrom_bcs_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_adaptive_qrom_bcs_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_B4_full128horizon_qrom_bcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_pq128_B4_full128horizon_qrom_bcs

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_classical_digest256_security_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.protocol16_classical_digest256_security_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.digest256_vs_digest512_quantum_bht_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.digest256_vs_digest512_quantum_bht_boundary
