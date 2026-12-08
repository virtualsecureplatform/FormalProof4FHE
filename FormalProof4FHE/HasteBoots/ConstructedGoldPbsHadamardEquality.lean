module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardExposure
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEquality
open ConstructedGoldPbsHadamardExposure (reader execution equality_decoded member)
open NativeGoldRelationCandidates (keyed tables family)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroVerifier (execute initial)
open ConstructedGoldClassicalStandardEntry (original program)
open OracleProgram (run)
noncomputable section

theorem event {M A : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (outer : OracleProgram.Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2) :
    let before := prior.prior.prior
    let native := before.built.context
    let source := tables (reader ctx.bundle dummy) (run outer world).run.2 native.shape before.prepared.keys.val
    ∀ admitted received count widths, before.machine.inner.state.equalities = [received] →
      NativeGoldSingleZeroRecovery.EqualityMiss native.shape admitted received count widths source →
      FirstReadMissKernel.Event (family (keyed (reader ctx.bundle dummy)) 4 18) outer world := by
  intro before native source admitted received count widths stored miss
  obtain ⟨⟨rt,made,_⟩,checked⟩ := execution ctx memory world prior _ computed
  have shape : native.shape = ConstructedGoldPbsHadamardContract.goldShape := ConstructedGoldPbsHadamardContract.shape _ _ _ _ _ _ made
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := NativeGoldRelationVerification.program_origin native ctx.single memory world before.prepared
    before.machine before.claim before.query before.terminal _ checked
  have complete : (execute native.shape native.proof.zero native.zeroFuel (initial before.prepared.parent native.shape native.proof.zero) world).1.inner.control =
      .finished [before.claim] := by rw [←machineAt]; exact finished
  obtain ⟨draw,points,facts,logs,budget,sampled⟩ := NativeGoldSingleEqualityValues.initialized before.prepared.parent native.shape
    native.proof.zero native.zeroFuel world [before.claim] complete
  rw [←machineAt] at facts
  have size : draw.request.count.val = 72 := facts.header.2.2.2.trans (by rw [shape]; rfl)
  have sub : (execute native.shape native.proof.zero native.zeroFuel (initial before.prepared.parent native.shape native.proof.zero) world).2.Sublist
      (run (NativeGoldRelationVerification.program native ctx.single memory) world).run.2 := by
    rw [NativeGoldRelationVerification.program_observations native ctx.single memory world before.prepared before.machine before.claim
      before.query before.terminal _ checked]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have ambient := ConstructedGoldPbsBlindKeyView.relation_observed (original ctx) memory world prior _ computed
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first outer (NativeFieldCollectorLogs.mono logs ((sub.trans ambient).trans observed))
    facts.completed.2.1 (by omega) (by decide +kernel)
  have decoded := equality_decoded ctx memory world prior reached result computed draw points facts
  have listed := member ctx.bundle dummy outer world _ first _ decoded
  simp only [NativeGoldRelationKeyDecoder.sources_keys] at listed
  apply NativeGoldRelationCandidates.equality_event _ 4 18 outer world _ first native.shape source listed admitted
    (by rw [shape]; rfl) (by rw [shape]; rfl)
  apply FirstReadMissKernel.missed_of_phase _ (fieldPhase draw.request) world rfl
  have same := (List.cons.inj (stored.symm.trans facts.stored)).1
  subst received
  refine ⟨budget,?_⟩
  rw [sampled]
  exact NativeGoldSingleEqualityValues.miss_event native.shape admitted points facts.count facts.widths source miss

open NativeFields (goldilocksModulus)
open MeasureTheory

theorem rate : FirstReadMissKernel.rate 4 18 ≤ 1/(2 : ENNReal)^236 := by
  have finite : (8 : NNReal)*((18 : NNReal)/(goldilocksModulus : ℕ))^4 ≤ 1/(2 : NNReal)^236 := by
    rw [←NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocksModulus]
  unfold FirstReadMissKernel.rate
  rw [show (2*4 : ℕ) = 8 from rfl]
  have modulus : (goldilocksModulus : NNReal) ≠ 0 := by
    norm_num [NativeFields.goldilocksModulus]
  have power : (2 : NNReal)^236 ≠ 0 := pow_ne_zero _ (by norm_num)
  simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_div modulus,ENNReal.coe_div power,
    ENNReal.coe_ofNat,ENNReal.coe_natCast,ENNReal.coe_one,Nat.cast_ofNat] using (ENNReal.coe_le_coe.mpr finite)

theorem lifetime_bound (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (coins : Measure PrivateCoinReplay.Tape) (code : List PrivateCoinByteMachine.Instruction)
    (publicData : InputIndexedOracle.Input) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) :
    (coins.prod InputIndexedOracle.law) {e | ∃ fuel, FirstReadMissKernel.Joint
      (family (keyed (reader bundle dummy)) 4 18) code publicData privateData fuel e} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^236) :=
  (FirstReadMissKernel.lifetime_bound _ (NativeGoldRelationCandidates.family_size _
    (NativeGoldRelationCandidates.keyed_size _) 4 18) coins code publicData privateData dummy).trans
    (mul_le_mul' le_rfl rate)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEquality
