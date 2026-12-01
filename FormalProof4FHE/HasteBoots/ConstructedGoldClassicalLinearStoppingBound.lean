module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime
@[expose] public section

/-! Actual initialized original compression misses are covered by two stage
stopping ledgers and the existing whole-program exceptional events. Origins,
canonical 8/5-bit configurations and models come from the complete run.
The ledger is still an observation charge, not physical attacker work. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open InputIndexedOracle (World law)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

abbrev single {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) :=
  (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.single

abbrev blindContext {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (receipt : NativeGoldPbsRadixLoop.Receipt Memory) :=
  receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
    (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before

def Miss {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World) : Prop :=
  ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory),
    (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))) ∧
    ((∃ receipt ∈ prior.prior.radix.receipts, ∃ layout : NativeGoldRadixLayout.Spec (blindContext ctx receipt) receipt.reached,
      ∃ common : OriginalGoldLinearValues.Common ctx.bundle .coefficients (ConstructedGoldClassicalStandardEntry.program ctx memory) (fun _ => 0)
        (NativeGoldRadixProgram.linearContext (blindContext ctx receipt) receipt.reached.assembly receipt.reached.relations)
        (single ctx) world receipt.reached.linearWork receipt.reached.linear,
        OriginalGoldLinearCompression.Miss ctx.bundle .coefficients (blindContext ctx receipt) world receipt.reached layout
          (ConstructedGoldClassicalStandardEntry.program ctx memory) (fun _ => 0) (single ctx) common) ∨
      ∃ layout : NativeGoldRadixLayout.Spec reached.context reached.radix,
        ∃ common : OriginalGoldLinearValues.Common ctx.bundle .finalCoefficients (ConstructedGoldClassicalStandardEntry.program ctx memory) (fun _ => 0)
          (NativeGoldRadixProgram.linearContext reached.context reached.radix.assembly reached.radix.relations)
          (single ctx) world reached.radix.linearWork reached.radix.linear,
          OriginalGoldLinearCompression.Miss ctx.bundle .finalCoefficients reached.context world reached.radix layout
            (ConstructedGoldClassicalStandardEntry.program ctx memory) (fun _ => 0) (single ctx) common)

theorem canonical {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts, (blindContext ctx receipt).input.config.bits = 8) ∧ reached.context.input.config.bits = 5 := by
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
  have config := (NativeGoldKeySwitchProgram.radixContext_spec (nativeContext original prior) reached.product reached.context native.context).1
  unfold NativeGoldKeySwitchWire.decomposition at config
  obtain ⟨length,_,same⟩ := Option.map_eq_some_iff.mp config
  have finalBits := (congrArg NativeGoldRadixBinding.Config.bits same).symm
  change reached.context.input.config.bits = (5 : NativeGoldPbsDigits.Bits) at finalBits
  refine ⟨?_,finalBits⟩
  intro receipt member
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,call⟩ := NativeGoldPbsRadixLoop.prepare_spec input receipt.call.half receipt.call checked.1.1
    change receipt.call.input.config.bits = 8
    rw [call]
    rfl

theorem covers {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (budget : ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) (world : World) (miss : Miss ctx memory world) :
    (∃ position, OriginalGoldLinearStoppingEvent.Hazard (ConstructedGoldClassicalStandardEntry.program ctx memory) ctx.bundle .coefficients 8 (single ctx) (fun _ => 0) position world) ∨
    (∃ position, OriginalGoldLinearStoppingEvent.Hazard (ConstructedGoldClassicalStandardEntry.program ctx memory) ctx.bundle .finalCoefficients 5 (single ctx) (fun _ => 0) position world) ∨
    ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world ∨
    ProgramReceiptCoverage.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world ∨
    ProgramReceiptCollision.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world := by
  obtain ⟨prior,reached,work,progress,computed,missing⟩ := miss
  have bits := canonical ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLinearSequence.initialized_models ctx memory world prior reached work progress computed budget with models | bad
  · rcases missing with ⟨receipt,member,layout,common,miss⟩ | ⟨layout,common,miss⟩
    · have ready := NativeGoldLinearPairFiber.radix_ready ctx.bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl)
        (ConstructedGoldClassicalStandardEntry.program ctx memory) _ (single ctx) world receipt.reached receipt.completed (models.1 receipt member)
      rcases OriginalGoldLinearStoppingEvent.covers (ConstructedGoldClassicalStandardEntry.program ctx memory) ctx.bundle .coefficients 8
          (blindContext ctx receipt) world receipt.reached layout (single ctx) (fun _ => 0) common ready miss (bits.1 receipt member) with hit | bad
      · exact Or.inl hit
      · exact Or.inr (Or.inr (Or.inr bad))
    · have ready := NativeGoldLinearPairFiber.radix_ready ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl)
        (ConstructedGoldClassicalStandardEntry.program ctx memory) _ (single ctx) world reached.radix reached.completed models.2
      rcases OriginalGoldLinearStoppingEvent.covers (ConstructedGoldClassicalStandardEntry.program ctx memory) ctx.bundle .finalCoefficients 5
          reached.context world reached.radix layout (single ctx) (fun _ => 0) common ready miss bits.2 with hit | bad
      · exact Or.inr (Or.inl hit)
      · exact Or.inr (Or.inr (Or.inr bad))
  · exact Or.inr (Or.inr (Or.inl bad))

def expectedCharge {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) : ENNReal :=
  ((∫⁻ world, OriginalGoldLinearStoppingLifetime.totalCharge (ConstructedGoldClassicalStandardEntry.program ctx memory) ctx.bundle .coefficients world ∂law) +
    ∫⁻ world, OriginalGoldLinearStoppingLifetime.totalCharge (ConstructedGoldClassicalStandardEntry.program ctx memory) ctx.bundle .finalCoefficients world ∂law) +
  ((∫⁻ world, ProgramReceiptCoverage.totalCharge (ConstructedGoldClassicalStandardEntry.program ctx memory) world ∂law) +
    ∫⁻ world, ProgramReceiptCollision.totalCharge (ConstructedGoldClassicalStandardEntry.program ctx memory) world ∂law)

theorem safe_bound {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (budget : ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) :
    law {world | Miss ctx memory world ∧ ¬ ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world} ≤
      expectedCharge ctx memory := by
  let program := ConstructedGoldClassicalStandardEntry.program ctx memory
  let blind := {world | ∃ position, OriginalGoldLinearStoppingEvent.Hazard program ctx.bundle .coefficients 8 (single ctx) (fun _ => 0) position world}
  let final := {world | ∃ position, OriginalGoldLinearStoppingEvent.Hazard program ctx.bundle .finalCoefficients 5 (single ctx) (fun _ => 0) position world}
  let receipt := {world | ProgramReceiptCoverage.Bad program world}
  let collision := {world | ProgramReceiptCollision.Bad program world}
  have included : {world | Miss ctx memory world ∧ ¬ ConstructedGoldClassicalScalarValuesAtFirst.Bad program world} ⊆
      (blind ∪ final) ∪ (receipt ∪ collision) := by
    rintro world ⟨miss,safe⟩
    rcases covers ctx memory budget world miss with hit | hit | bad | bad | bad
    · exact Or.inl (Or.inl hit)
    · exact Or.inl (Or.inr hit)
    · exact False.elim (safe bad)
    · exact Or.inr (Or.inl bad)
    · exact Or.inr (Or.inr bad)
  exact (measure_mono included).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans
      (add_le_add
        (add_le_add (OriginalGoldLinearStoppingLifetime.lifetime program ctx.bundle .coefficients 8 (single ctx) (fun _ => 0))
          (OriginalGoldLinearStoppingLifetime.lifetime program ctx.bundle .finalCoefficients 5 (single ctx) (fun _ => 0)))
        (add_le_add (ProgramReceiptCoverage.bad_le program) (ProgramReceiptCollision.bad_le program)))))

theorem bound {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (budget : ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) :
    law {world | Miss ctx memory world} ≤
      law {world | ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world} + expectedCharge ctx memory := by
  have included : {world | Miss ctx memory world} ⊆
      {world | ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world} ∪
      {world | Miss ctx memory world ∧ ¬ ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world} := by
    intro world miss
    by_cases bad : ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world
    · exact Or.inl bad
    · exact Or.inr ⟨miss,bad⟩
  exact (measure_mono included).trans ((measure_union_le _ _).trans (add_le_add le_rfl (safe_bound ctx memory budget)))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound
