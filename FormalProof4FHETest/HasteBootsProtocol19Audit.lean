import FormalProof4FHE.HasteBoots.Protocol19BeepSecurity
import FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge
import FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor
import FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep
import FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext
import FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit
import FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs

/-! Axiom audit for **HasteBoots Protocol 19 (`BEEP v2` + `E_3` Classical-128 & `E_5` PQ-128 QROM)**:
1. Direct vendored `BEEP.Scalar.Setup.main_thm` (Theorem 3.4, ZERO MCA) instantiation,
2. Direct vendored `BEEP.IOR.Setup.beepSwitch_rbr` (Theorem 4.6/4.7, ZERO MCA) instantiation,
3. Worst-case `E_3` (`2^192`) & `E_5` (`2^320`) `m = 5` DEEP sampling & folding bounds,
4. End-to-end `v17` & `v18` Classical-128 (`E_3`, `≤ 2^(-129)` RBR) and PQ-128 QROM (`E_5`, `≤ 2^(-266)`
   RBR -> `≤ 2^(-128)` adaptive straight-line Non-Programmable QROM) theorems. -/

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_theorem34_direct_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_theorem34_direct_concrete

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_ior_switch_step_complete_and_rbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_ior_switch_step_complete_and_rbr

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_e3_e5_round_bounds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_e3_e5_round_bounds_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_e3_classical_rbr_129' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_e3_classical_rbr_129

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_e5_pq128_rbr_266' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_e5_pq128_rbr_266

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_e5_pq128_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_e5_pq128_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_nprom_and_npqrom_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_nprom_and_npqrom_summary

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_ior_multi_round_rbr_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.beep_ior_multi_round_rbr_sum

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_v18_k32_k64_and_b16_nopow_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_v18_k32_k64_and_b16_nopow_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_rust_descriptor_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_rust_descriptor_bridge

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.shared_key_fold_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.shared_key_fold_soundness

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.batchfold_linear_combine_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.batchfold_linear_combine_soundness

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.sumcheck_round_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.sumcheck_round_soundness

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.batchfold_sparse_total_rbr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.batchfold_sparse_total_rbr_le

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.mult_gkr_total_rbr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.mult_gkr_total_rbr_le

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.beep_veil_zk_msample_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.beep_veil_zk_msample_vanishing

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_4c_list_certs_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_4c_list_certs_valid

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_4c_tight_nopow_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_4c_tight_nopow_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_4c_ledger_free_rom_and_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_4c_ledger_free_rom_and_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.zero_acc_wire_elimination_step_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.zero_acc_wire_elimination_step_soundness

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.hypercube_ks_stacking_constant_tables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.hypercube_ks_stacking_constant_tables

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave7_v18_ks_zero_acc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave7_v18_ks_zero_acc_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave7_v18_rom_and_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave7_v18_rom_and_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.zk_batchfold_mask_soundness_and_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness.zk_batchfold_mask_soundness_and_hvzk

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave8_v18_k128_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave8_v18_k128_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave8_v18_k128_rom_and_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave8_v18_k128_rom_and_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_v18_k256_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_v18_k256_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_v18_k256_rom_and_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_v18_k256_rom_and_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_zk_batchfold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_zk_batchfold_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_zk_batchfold_veil_hvzk_and_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepSecurity.protocol19_beep_wave9_zk_batchfold_veil_hvzk_and_qrom_128

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.rsDeepEvader_isErrorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.rsDeepEvader_isErrorBound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_firstOrder_to_beep_listDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_firstOrder_to_beep_listDecodable

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_lineProfile_to_beep_listDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_lineProfile_to_beep_listDecodable

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_uniformFirstOrder_to_beep_listDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_uniformFirstOrder_to_beep_listDecodable

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_uniformCapacity_to_beep_listDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.arklib_2026_2056_uniformCapacity_to_beep_listDecodable

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.goldilocks_arklib_2026_2056_listDecodable_all_whir_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.goldilocks_arklib_2026_2056_listDecodable_all_whir_rates

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.goldilocks_arklib_beep_theorem34_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.goldilocks_arklib_beep_theorem34_unconditional

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.protocol19_arklib_2026_2056_beep_v18_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.protocol19_arklib_2026_2056_beep_v18_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.protocol19_arklib_2026_2056_beep_top_level_hvzk_nprom_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ArkLibBridge.protocol19_arklib_2026_2056_beep_top_level_hvzk_nprom_qrom

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.iorComp_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.iorComp_complete

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.iorComp_rbrKnowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.iorComp_rbrKnowledgeSound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.goldilocks_arklib_beepIor_batch_complete_and_rbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.goldilocks_arklib_beepIor_batch_complete_and_rbr

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.goldilocks_arklib_beepIor_switch_complete_and_rbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.goldilocks_arklib_beepIor_switch_complete_and_rbr

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.goldilocks_beepIor_two_row_pin_and_deep_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.goldilocks_beepIor_two_row_pin_and_deep_bounds

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.whir_candidates_card_le_to_beep_listDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19MultiRoundBeepIor.whir_candidates_card_le_to_beep_listDecodable

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.v18_prefix_acc_telescope_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.v18_prefix_acc_telescope_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.v18_hypercube_ks_stacking_lwe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.v18_hypercube_ks_stacking_lwe_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.v18_wired_dag_ciphertext_induction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.v18_wired_dag_ciphertext_induction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.zero_wire_dag_routing_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.zero_wire_dag_routing_soundness

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.protocol19_wave10_b32_batched_keys_and_zero_wire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.protocol19_wave10_b32_batched_keys_and_zero_wire_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.protocol19_wave10_rust_lean_lockstep_and_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19SemanticAndLockstep.protocol19_wave10_rust_lean_lockstep_and_qrom

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_private_plaintext_blinding_half_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_private_plaintext_blinding_half_uniform

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_private_plaintext_cfs17_deg3_hvzk_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_private_plaintext_cfs17_deg3_hvzk_bijection

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.zero_wire_cfs17_deg4_hvzk_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.zero_wire_cfs17_deg4_hvzk_bijection

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_private_plaintext_boolean_and_onehot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_private_plaintext_boolean_and_onehot_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.goldilocks_modswitch_two_eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.goldilocks_modswitch_two_eq_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_zk_batchfold_and_private_plaintext_complete_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19V18HvzkAndPrivatePlaintext.protocol19_v18_zk_batchfold_and_private_plaintext_complete_security

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.beepIor_merkle_stack_vcvio_multiExtractable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.beepIor_merkle_stack_vcvio_multiExtractable

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.vcvio_merkle_qrom_errors_512bit_negligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.vcvio_merkle_qrom_errors_512bit_negligible

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_vcvio_quantum_search_512bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_vcvio_quantum_search_512bit

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_beepIor_vcvio_npqrom_bcs_master' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_beepIor_vcvio_npqrom_bcs_master

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.habock_logup_pole_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.habock_logup_pole_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.habock_logup_rational_identity_implies_cleared_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.habock_logup_rational_identity_implies_cleared_eval_zero

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.habock_logup_degree_and_sz_roots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.habock_logup_degree_and_sz_roots_le

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.paired_byte_range_zmod_lt_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.paired_byte_range_zmod_lt_modulus

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.private_circuit_offline_binding_sound_and_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.private_circuit_offline_binding_sound_and_hvzk

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.protocol19_wave12_composed_zero_wire_private_circuit_complete_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.protocol19_wave12_composed_zero_wire_private_circuit_complete_security

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.beepIor_vcvio_parallelFinding_qrom_fs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.beepIor_vcvio_parallelFinding_qrom_fs_sound

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_vcvio_quantumComp_npqrom_bcs_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_vcvio_quantumComp_npqrom_bcs_composed

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.negacyclic_ntt_constant_term_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.negacyclic_ntt_constant_term_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.negacyclic_ntt_rotation_mul_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.negacyclic_ntt_rotation_mul_exact

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.private_lut_zero_wire_dual_blinding_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19ZeroWireAndPrivateCircuit.private_lut_zero_wire_dual_blinding_hvzk

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.multiRound_beepIor_vcvio_bcs_compiler_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.multiRound_beepIor_vcvio_bcs_compiler_reduction

/-- info: 'FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_v18_multiRound_bcs_compiled_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol19BeepIorVcvioQromBcs.protocol19_v18_multiRound_bcs_compiled_qrom_128
