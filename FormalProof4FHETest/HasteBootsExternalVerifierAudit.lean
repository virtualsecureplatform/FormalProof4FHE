module
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixHandoff
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupForkCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupScalarCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupBodyCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupHelpersCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeferredCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalComparisonCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalComparisonRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixPairCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixBodyAllowance
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixPairRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireExcess
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWorkRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialWorkRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonCompletionRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAdaptiveRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialOpeningCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalFirstLookupRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttMinimum
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeployment

import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCases
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTransmission
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalColumnBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchLifetime
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchCharges
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRootWork
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBlindRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBlindTransforms
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSoundness
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCachedSoundness
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRequestBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExpectedBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPublicBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMeteredRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchGrowth
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
import all FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalScheduler

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_uncovered_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_uncovered_rate

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bad_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bad_measurable

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.submissions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.submissions_le

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_first_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_first_uncovered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.firstBadAt_new_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.firstBadAt_new_request

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bad_history_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bad_history_cases

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_uncovered_of_transmission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_uncovered_of_transmission

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.selected_columns_product_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.selected_columns_product_lifetime

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.primitive_fresh_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.primitive_fresh_targets

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.setup_shake_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.setup_shake_uniform

section
open FormalProof4FHE.HasteBoots
open ConstructedGoldPbsExternalVerifier
open InputIndexedOracle (Input Coordinate)

/-- A later verifier hash has the same coordinates as a setup hash. -/
example (key : Input) (digest : Input) (i : Fin 64) :
    firstSource [(.setup,.hash key digest),(.verifier 3,.hash key digest)] (.inr (key,i)) = some .setup := by
  simp [firstSource,ObservationReplay.coordinates,List.find?]

/-- An omitted setup hash can defeat replay even when the submitted
verification has no new coordinates. The verifier log is unrestricted here. -/
example {M : Type} (setup : OracleProgram.Program (Deployment M)) (cmp : ConstructedGoldPbsMachineHistory.Adversary M)
    (e : PrivateCoinReplay.Tape × InputIndexedOracle.World) (obs : NativeTranscript.Observation)
    (fromSetup : obs ∈ (OracleProgram.run setup e.2).run.2)
    (omitted : ∀ fuel, obs ∉ (ConstructedGoldPbsMachineHistory.result cmp fuel e).2)
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (mem : M) :
    ¬Replay setup cmp e ctx mem := by
  rintro ⟨fuel,included,_⟩
  exact omitted fuel (included fromSetup)
end

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.fresh_hash_hits_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.fresh_hash_hits_setup

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_uncovered_column_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_uncovered_column_budget

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.native_batch_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.native_batch_prefix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.batch_sites_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.batch_sites_lifetime

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.batch_457_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.batch_457_sites

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_batch_457' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_batch_457

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.caller_batch_funded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.caller_batch_funded

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.caller_and_funded_batch_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.caller_and_funded_batch_lifetime

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_read_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_read_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wrong_batch_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wrong_batch_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wrong_batch_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wrong_batch_lifetime

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_root_bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_receipt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_receipt_bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_batch_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_batch_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.public_batch_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.public_batch_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_batch_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_batch_remainder

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wrong_single_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wrong_single_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.opening_hit_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.opening_hit_rate

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.opening_excess_of_verifier_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.opening_excess_of_verifier_length

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_opening_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_opening_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bad_opening_or_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bad_opening_or_stage

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_stage_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_stage_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_stage_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_stage_remainder

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_early_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_early_receipts

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.expected_observations_of_verifier_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.expected_observations_of_verifier_length

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.program_root_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.program_root_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_transcript_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_transcript_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_transcript_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_transcript_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.lifetime_program_risk_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.lifetime_program_risk_on

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_extraction_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_extraction_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_switch_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_switch_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_radix_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_radix_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_or_lookup_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_or_lookup_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_blind_lookup_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_blind_lookup_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.expected_volume_of_local_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.expected_volume_of_local_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_local_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_local_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_accumulator_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_accumulator_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_remaining_blind_lookup_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_remaining_blind_lookup_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_after_accumulator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_after_accumulator

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switching_job_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switching_job_shape

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.program_lookup_degree_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.program_lookup_degree_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_lookup_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_lookup_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_lookup_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_lookup_job

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_blind_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_blind_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_transform_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_transform_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_product_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_blind_product_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_blind_product_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.work_128_of_blind_product_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_linkage_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_linkage_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_product_check_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.external_product_check_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.blind_digit_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.blind_digit_covered

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.remaining_blind_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.remaining_blind_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_work_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_work_of_budget

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_work_of_local_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.adaptive_external_work_of_local_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_root_or_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_root_or_safe

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupExists.encodedPayload_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupExists.encodedPayload_encodes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.setup_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.setup_input_bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.setup_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup.setup_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.setup_volume_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.setup_volume_paid

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.expected_opening_excess_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.expected_opening_excess_of_length

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_work_of_request_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_work_of_request_costs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec.decode_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec.decode_iff

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.canonical_request_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.canonical_request_work_128

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost.single_opening_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost.single_opening_budget

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost.batch_opening_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost.batch_opening_budget

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_work_of_tick_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.cached_external_work_of_tick_means

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost.field_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost.field_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost.index_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost.index_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost.validation_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost.validation_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec.public_request_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec.public_request_size

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.canonical_preflight_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.canonical_preflight_reject

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.public_affine_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.public_affine_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost.inner_binding_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost.inner_binding_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec.inner_binding_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec.inner_binding_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.payload_rejected_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.payload_rejected_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.payload_affine_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.payload_affine_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost.hadamard_preflight_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost.hadamard_preflight_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost.first_challenge_parent_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost.first_challenge_parent_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost.first_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost.first_tick

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.window_bound

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.external_retry_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.external_retry_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.field_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.field_budget

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.sampling_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.sampling_segment

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.opening_excess_le_meter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.opening_excess_le_meter

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.metered_external_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.metered_external_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.metered_false_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.metered_false_acceptance

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.metered_external_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.metered_external_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.single_opening_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.single_opening_count

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.batch_opening_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.batch_opening_count

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.relation_opening_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.relation_opening_count

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.hadamard_after_zero_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost.hadamard_after_zero_count

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.prime_finished_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.prime_finished_size

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.single_opening_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.single_opening_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.batch_opening_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.batch_opening_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.calibrated_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.calibrated_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.calibrated_single_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.calibrated_single_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.calibrated_batch_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.calibrated_batch_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.accepted_single_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.accepted_single_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.relation_opening_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.relation_opening_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.hadamard_opening_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.hadamard_opening_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.hadamard_opening_payload_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.hadamard_opening_payload_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth.hadamard_zero_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth.hadamard_zero_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth.opening_parent_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth.opening_parent_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth.hadamard_after_zero_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth.hadamard_after_zero_volume

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.hadamard_zero_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.hadamard_zero_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.hadamard_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.hadamard_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.budget_544' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.budget_544

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.hadamard_entry_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost.hadamard_entry_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_ntt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_ntt

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_ntt_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_ntt_allowance

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent.finished_zero_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent.finished_zero_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent.handoff_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent.handoff_parent

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost.prepared_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost.prepared_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost.sampling_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost.sampling_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost.first_sampling_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost.first_sampling_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.accepted_batch_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.accepted_batch_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.ntt_batch_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.ntt_batch_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.ntt_batch_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.ntt_batch_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost.child_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost.child_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost.child_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost.child_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_radix_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_radix_allowance

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.prepared_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.prepared_sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.before_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.before_lookup

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.lookup_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.lookup_parent

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_radix_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_radix_handoff

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_first_lookup_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_first_lookup_allowance

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_prepare_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_prepare_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_prepare_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_prepare_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_radix_meter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_before_radix_meter

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_lookup_excess_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_lookup_excess_support

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_lookup_excess_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.first_lookup_excess_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.checked_multiplicity_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.checked_multiplicity_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_begin_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_begin_split

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_begin_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_begin_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.completed_collector_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.completed_collector_extra

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.completed_registration_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.completed_registration_extra

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_comparison_packet_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_comparison_packet_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.collector_scalar_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.collector_scalar_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_scalar_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_scalar_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.scalar_terminal_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.scalar_terminal_extra

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_close_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_close_frames

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_body_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_body_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_protocol_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_protocol_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.closed_protocol_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.closed_protocol_extra

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_closed_lookup_packet_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_closed_lookup_packet_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_helper_loop_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_helper_loop_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.prepared_helper_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.prepared_helper_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_lookup_helpers_packet_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_lookup_helpers_packet_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_source_claims_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_source_claims_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.deferred_batch_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.deferred_batch_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_deferred_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_deferred_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_lookup_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.comparison_lookup_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.prepared_radix_opening_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.prepared_radix_opening_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_complete_comparison_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.first_complete_comparison_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_first_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_first_comparison

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.comparison_excess_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.comparison_excess_support

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.comparison_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.comparison_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.radix_half_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.radix_half_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.radix_pair_packet_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.radix_pair_packet_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.short_radix_bodies_of_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.short_radix_bodies_of_fuel

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.radix_pair_short_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost.radix_pair_short_allowance

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_radix_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_radix_pair

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.radix_pair_excess_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.radix_pair_excess_support

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.radix_pair_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.radix_pair_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.batch_cost_for_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.batch_cost_for_queries

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.batch_growth_for_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume.batch_growth_for_queries

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost.built_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost.built_inputs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost.accumulator_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost.accumulator_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.radix_accumulator_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.radix_accumulator_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.accumulator_tail_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.accumulator_tail_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.accumulator_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.accumulator_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_accumulator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_accumulator

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.accumulator_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.accumulator_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.handoff_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.handoff_inputs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.preparation_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.preparation_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.prepared_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.prepared_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.ntt_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost.ntt_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost.product_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost.product_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost.finished_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost.finished_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialOpeningCost.opening_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialOpeningCost.opening_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialCost.monomial_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialCost.monomial_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_packet_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_packet_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_tail_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_tail_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_monomial

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.monomial_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost.binding_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost.binding_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost.binding_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost.binding_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost.lane_sampling_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost.lane_sampling_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputCost.input_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputCost.input_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate.split_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate.split_run

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate.gate_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate.gate_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_input_packet_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_input_packet_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_input_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_input_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_switch_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_switch_input

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_input_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_input_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost.transforms_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost.transforms_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_ntt_packet_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_ntt_packet_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_ntt_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_ntt_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_switch_ntts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_switch_ntts

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_ntt_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.switch_ntt_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost.growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost.zero_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost.zero_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost.finished_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost.finished_growth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings.source_roles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings.source_roles

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings.preflight_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings.preflight_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings.opening_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings.opening_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost.relation_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost.relation_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost.after_ntt_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost.after_ntt_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_product_packet_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_product_packet_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_product_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_product_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_product

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_product_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_product_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.reached_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.reached_sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.binding_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.binding_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.assembly_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.assembly_bounds

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.linear_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.linear_geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.linear_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.linear_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.before_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.before_lookup

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.lookup_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation.lookup_parent

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_linear_packet_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_linear_packet_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_radix_linear_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_radix_linear_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_radix_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_radix_linear

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_radix_linear_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_radix_linear_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation.request_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation.request_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation.prepare_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation.prepare_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation.fork_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation.fork_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.final_transform_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.final_transform_bytes

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPrelude.begin_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPrelude.begin_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody.body_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody.body_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody.protocol_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody.protocol_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_radix_linear_prefix_details' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_radix_linear_prefix_details

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_comparison_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_comparison_body

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_comparison_body_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_comparison_body_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonHelpers.helper_loop_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonHelpers.helper_loop_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred.source_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred.source_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred.deferred_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred.deferred_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonCost.lookup_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonCost.lookup_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionCost.program_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionCost.program_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_comparison_prefix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_comparison_prefix_cost

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_through_key_comparison

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_comparison_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.key_comparison_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_work_through_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.wire_work_through_extraction

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bounded_lookup_remainder_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bounded_lookup_remainder_empty

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.lookup_body_exception_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.lookup_body_exception_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bounded_lookup_retry_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.bounded_lookup_retry_work_128

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.fast_wire_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.fast_wire_prefix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.first_slow_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.first_slow_wire

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.adaptive_request_retry_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.adaptive_request_retry_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.lifetime_retry_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk.lifetime_retry_paid

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.volumePrefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.volumePrefix_spec

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_volume_risk_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_volume_risk_on

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_root_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_root_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.root_or_retry_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.root_or_retry_paid

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_reference_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_reference_risk

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.trace_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.trace_lookup

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_relations_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_relations_paid

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_openings_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.clean_openings_paid

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.calibrated_adaptive_work_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier.calibrated_adaptive_work_128
