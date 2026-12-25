module
import all FormalProof4FHE.HasteBoots.WhirNoPowQueries
import all FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity

/-! Axiom and smoke audit for standalone permissionless Protocol 13 No-PoW (`t_0 = 122, pow_bits = 0`). -/

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoPowQueries.drawnNoPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoPowQueries.drawnNoPow

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoPowQueries.machine_first_exposure_noPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoPowQueries.machine_first_exposure_noPow

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoPowQueries.outside_search_noPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoPowQueries.outside_search_noPow

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_candidate_ledger_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_candidate_ledger_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_all_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_all_listed

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_prefix_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_prefix_work_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_candidate_checked_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_candidate_checked_work_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.goldPbs_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.goldPbs_circuit_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.role0_round0_noPow_122_query_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.role0_round0_noPow_122_query_bound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_expectedWorkSecurity_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_expectedWorkSecurity_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_expectedWorkSecurity_knowledge_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.protocol13NoPow_expectedWorkSecurity_knowledge_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.calibrated_122_noPow_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol13NoPowSecurity.calibrated_122_noPow_work_128
