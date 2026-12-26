module
import all FormalProof4FHE.HasteBoots.Protocol15BatchSecurity

/-! Axiom audit for HasteBoots Protocol 13+ / Protocol 15 upgrades:
Joint-Tree witness+borrow stacking, `BatchFold`/`PlainBatchFold` sparse degree-2 claim aggregation,
No-PoW 512-bit-SHAKE256 Blowup Pareto schedules (`B = 2, 4, 8`), and Shared-Key `K`-Gate Multi-PBS
(`1 ≤ K ≤ 1024`) 128-bit `ExpectedWorkSecurity`. -/

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.role0JointWitnessSlot_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.role0JointWitnessSlot_injective

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.role2JointWitnessSlot_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.role2JointWitnessSlot_injective

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.remapRole0BatchIdx_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.remapRole0BatchIdx_bounds

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.noPow_pareto_schedules_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.noPow_pareto_schedules_valid

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.role0_round0_noPow_82_B8_query_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.role0_round0_noPow_82_B8_query_bound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_B4_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_B4_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_B8_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_B8_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_B2_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_B2_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.goldPbsBatch_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.goldPbsBatch_circuit_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_expectedWorkSecurity_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_expectedWorkSecurity_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_expectedWorkSecurity_knowledge_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol15BatchSecurity.protocol15Batch_expectedWorkSecurity_knowledge_128
