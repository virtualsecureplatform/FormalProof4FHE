module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
@[expose] public section

/-! Initialized actual scalar terminals equal their original decoder value,
or have causal PCS coverage with their fixed original constructor origin. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldRadixProgram (lookupContext)
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem radix_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) :
    (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
  have first : (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2 := by
    simp only [ConstructedGoldClassicalAccumulatorEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have second : (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2 := by
    simp only [ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have third : (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
    simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact first.trans (second.trans third)

private theorem key_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
      ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

private theorem native_radix_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldRadixProgram.program reached.context ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch
      reached.product.progress.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) original.single original.batch
    prior.progress.memory world reached _ actual.2
  have included : (run (NativeGoldRadixProgram.program reached.context original.single original.batch reached.product.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) original.single original.batch prior.progress.memory) world).run.2 := by
    rw [native]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  exact included.trans (key_observed ctx memory world prior reached work progress computed)

def RadixValues {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : ConstructedGoldNativeScalarSource.Original stage)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  OriginalGoldLookupScalarValues.Values bundle stage (lookupContext ctx reached) world after.prepared after.batches original program (fun _ => 0)

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      RadixValues ctx.monomial.accumulator.radix.ntt.bundle .coefficients (Or.inl rfl) (program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput ctx.monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached receipt.completed) ∨
      NativeRootFamilyLifetime.Bad (fun _ => 0) (run (program ctx memory) world).run.2 := by
  by_cases bad : NativeRootFamilyLifetime.Bad (fun _ => 0) (run (program ctx memory) world).run.2
  · exact Or.inr bad
  left
  intro receipt member
  let radix := ctx.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_blind ctx memory world prior reached work progress computed receipt member
  have frames := ConstructedGoldClassicalLookupReceiptFrames.initialized_blind ctx memory world prior reached work progress computed receipt member
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    (.done prior.prior.radix) accumulator.1
  have loopLog : (run (ConstructedGoldClassicalRadixEntry.tailProgram radix prior.prior.ntt) world).run.2.Sublist
      (run (ConstructedGoldClassicalRadixEntry.program radix memory) world).run.2 := by
    simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,
      ConstructedGoldClassicalRadixEntry.afterNtt,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · rcases OriginalGoldLookupScalarValues.radix radix.ntt.bundle .coefficients (Or.inl rfl) (fun _ => 0) (program ctx memory)
      (receipt.call.context input.runtime receipt.before) radix.ntt.single radix.ntt.batch receipt.memory world
      receipt.reached receipt.lookup receipt.completed checked.1.2.1 checked.1.2.2
      (checked.2.trans (loopLog.trans (radix_observed ctx memory world))) roles frames with values | impossible
    · exact values
    · exact (bad impossible).elim

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 →
      (RadixValues ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients (Or.inr rfl) (program ctx memory)
        reached.context world reached.radix reached.completed ∨
      NativeRootFamilyLifetime.Bad (fun _ => 0) (run (program ctx memory) world).run.2) := by
  intro bits
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_key ctx memory world prior reached work progress computed
  have frames := ConstructedGoldClassicalLookupReceiptFrames.initialized_key ctx memory world prior reached work progress computed bits
  exact OriginalGoldLookupScalarValues.radix original.bundle .finalCoefficients (Or.inr rfl) (fun _ => 0) (program ctx memory)
    reached.context original.single original.batch reached.product.progress.memory world reached.radix reached.lookup reached.completed
    native.radix native.completed (native_radix_observed ctx memory world prior reached work progress computed) roles frames

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (((∀ receipt ∈ prior.prior.radix.receipts,
        RadixValues ctx.bundle .coefficients (Or.inl rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          world receipt.reached receipt.completed) ∧
      RadixValues ctx.bundle .finalCoefficients (Or.inr rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
        reached.context world reached.radix reached.completed) ∨
      NativeRootFamilyLifetime.Bad (fun _ => 0) (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2) := by
  have blind := initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
  have key := initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed (by change 5 ≤ 20; decide +kernel)
  rcases blind with values | bad
  · rcases key with final | bad
    · exact Or.inl ⟨values,final⟩
    · exact Or.inr bad
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues
