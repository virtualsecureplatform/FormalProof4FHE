module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearReaders
@[expose] public section

/-! Both original initialized radix families have their full linear source
parameter preimages available at each original reader cut, outside the one
existing context-target event. Reader, log, framing and context origins come
from the same actual complete standard execution. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearContextCuts
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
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

def RadixCuts {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : NativeGoldRadixProgram.Context) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) : Prop :=
  NativeGoldLinearContextCuts.AtFirst program
    (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (((∀ receipt ∈ prior.prior.radix.receipts,
      RadixCuts (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached) ∧
      RadixCuts (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context world reached.radix) ∨
      ProgramContextTarget.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  by_cases bad : ProgramContextTarget.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world
  · exact Or.inr bad
  left
  have selected := ConstructedGoldClassicalLinearReaders.initialized_standard ctx memory world prior reached work progress computed
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    (.done prior.prior.radix) accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext original prior) radix.ntt.single radix.ntt.batch prior.progress.memory
    world reached _ keySwitch.2
  constructor
  · intro receipt member
    have loopLog : (run (ConstructedGoldClassicalRadixEntry.tailProgram radix prior.prior.ntt) world).run.2.Sublist
        (run (ConstructedGoldClassicalRadixEntry.program radix memory) world).run.2 := by
      simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,
        ConstructedGoldClassicalRadixEntry.afterNtt,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact List.sublist_append_right _ _
    have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
      ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
    rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
    · cases old
    · rcases NativeGoldLinearContextCuts.radix (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context input.runtime receipt.before) radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup
        checked.1.2.1 (checked.2.trans (loopLog.trans (radix_observed original memory world))) (selected.1 receipt member) with cuts | impossible
      · exact cuts
      · exact (bad impossible).elim
  · rcases NativeGoldLinearContextCuts.radix (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context radix.ntt.single radix.ntt.batch
      reached.product.progress.memory world reached.radix reached.lookup native.radix
      (native_radix_observed original memory world prior reached work progress computed) selected.2 with cuts | impossible
    · exact cuts
    · exact (bad impossible).elim

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearContextCuts
