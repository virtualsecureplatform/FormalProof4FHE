module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
@[expose] public section

/-! Original used registry slots retain their actual accepted batch owner,
query/value indices and allocated parameters throughout initialized PBS. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts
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

def AllocatedSources {Memory : Type} (bundle : Bundle) (stage : Stage) (ctx : NativeGoldRadixProgram.Context)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ∀ slot : Fin reached.assembly.registry.val.length,
    NativeSharedSourceClaims.used reached.requests slot = true →
      ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
        LookupSourceParameterAssociation.Associated (lookupContext ctx reached) after.prepared after.batches slot receipt ∧
        receipt.call.oracle.parameters = parameters bundle stage

theorem allocated {Memory : Type} (bundle : Bundle) (stage : Stage) (ctx : NativeGoldRadixProgram.Context)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (sources : NativeGoldRadixSourceReceipts.Sources ctx reached after)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage)) :
    AllocatedSources bundle stage ctx reached after := by
  intro slot used
  obtain ⟨receipt,associated⟩ := sources slot used
  exact ⟨receipt,associated,associated.2.1.trans (roles _ (List.get_mem _ _))⟩

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      AllocatedSources ctx.monomial.accumulator.radix.ntt.bundle .coefficients
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput ctx.monomial.accumulator.radix).runtime receipt.before)
        receipt.reached receipt.completed) ∨
      NativeRootFamilyLifetime.Bad (fun _ => 0) (run (program ctx memory) world).run.2 := by
  by_cases bad : NativeRootFamilyLifetime.Bad (fun _ => 0) (run (program ctx memory) world).run.2
  · exact Or.inr bad
  left
  intro receipt member
  let radix := ctx.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_blind ctx memory world prior reached work progress computed receipt member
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
  · rcases NativeGoldRadixSourceReceipts.completed (fun _ => 0) (program ctx memory) (receipt.call.context input.runtime receipt.before)
      radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed checked.1.2.1 checked.1.2.2
      (checked.2.trans (loopLog.trans (radix_observed ctx memory world))) with sources | impossible
    · exact allocated radix.ntt.bundle .coefficients _ receipt.reached receipt.completed sources roles
    · exact (bad impossible).elim

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    AllocatedSources ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients reached.context reached.radix reached.completed ∨
      NativeRootFamilyLifetime.Bad (fun _ => 0) (run (program ctx memory) world).run.2 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_key ctx memory world prior reached work progress computed
  rcases NativeGoldRadixSourceReceipts.completed (fun _ => 0) (program ctx memory) reached.context original.single original.batch
    reached.product.progress.memory world reached.radix reached.lookup reached.completed native.radix native.completed
    (native_radix_observed ctx memory world prior reached work progress computed) with sources | bad
  · exact Or.inl (allocated original.bundle .finalCoefficients _ reached.radix reached.completed sources roles)
  · exact Or.inr bad

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (((∀ receipt ∈ prior.prior.radix.receipts,
        AllocatedSources ctx.bundle .coefficients
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          receipt.reached receipt.completed) ∧
      AllocatedSources ctx.bundle .finalCoefficients reached.context reached.radix reached.completed) ∨
      NativeRootFamilyLifetime.Bad (fun _ => 0) (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2) := by
  have blind := initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
  have key := initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
  rcases blind with sources | bad
  · rcases key with final | bad
    · exact Or.inl ⟨sources,final⟩
    · exact Or.inr bad
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts
