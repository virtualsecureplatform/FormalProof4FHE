module
public import FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
public import FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPublicKeyBounds
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames
@[expose] public section

/-! A real complete-PBS run reaching final key switch supplies the earlier
public-key payload counts as well as original profile, binding and NTT runs.
No framing, size, geometry, source or security certificate is an input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalInitialFrames
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldPbsParameters (retained)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    Framed prior.prior.prior.parent ∧ Framed prior.prior.prior.binding.parent ∧
      Framed prior.prior.prior.progress.parent ∧ Framed prior.prior.ntt.parent := by
  let original := ctx.monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have keyBound := NativeGoldKeySwitchPublicKeyBounds.completed (nativeContext ctx prior) original.single original.batch
    prior.progress.memory world reached result actual.2
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ actual.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world before prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin ctx.monomial.accumulator.radix memory world before prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin original memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have facts := ConstructedGoldClassicalPbsEntry.initialized original.bundle original.id original.lutStep original.repetitions original.binary original.switching
    original.statement original.proof original.runtime original.single memory world before.profile before.parent before.inputs before.binding before.keys before.built
    before.prepared before.machine before.claim before.query before.terminal before.progress ntt.1
  have profile : Framed before.parent := by
    rw [facts.2.1,facts.1]
    exact NativeGoldProfileFrames.parent_framed original.bundle.specification _
  have construction := ConstructedGoldClassicalPbsEntry.program_origin original.bundle original.id original.lutStep original.repetitions original.binary original.switching
    original.statement original.proof original.runtime original.single memory world before.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin before.profile (retained original.bundle)
    (ConstructedGoldClassicalPbsEntry.expected original.id original.lutStep original.repetitions original.binary original.switching)
    original.statement original.proof original.runtime original.single memory world before.parent before.inputs _ construction.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained original.bundle) _ original.statement original.proof.payload
    (NativeGoldClassicalPbsEntry.execution original.runtime before.parent) original.single memory world before.binding before.keys before.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := inner.2.1
  have counts := NativeGoldPbsHadamardContext.counts _ _ before.built constructed
  have binary : original.binary.roots.val.length ≤ 128 := by
    have rootCount : original.binary.roots.val.length = 2*before.built.digits.val := counts.2.2.2.2.1
    have bounded := counts.2.1
    omega
  have extension := NativeGoldInnerBindingFrames.binding (retained original.bundle)
    (ConstructedGoldClassicalPbsEntry.expected original.id original.lutStep original.repetitions original.binary original.switching).inner
    original.statement original.proof.payload.sources before.parent world before.binding inner.1 before.inputs facts.2.2.2.1
    (by rfl) (by rfl) binary keyBound
  have bound := NativeTranscriptFraming.of_extension profile extension
  have hadamard := ConstructedGoldClassicalHadamardFrames.initialized original memory world before ntt.1
  have transformed := ConstructedGoldClassicalHadamardFrames.initialized_ntt original memory world before prior.prior.shape prior.prior.ntt radix.1
  exact ⟨profile,bound,hadamard.2 bound,transformed.2 bound⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalInitialFrames
