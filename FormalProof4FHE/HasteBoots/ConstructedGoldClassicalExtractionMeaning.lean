module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction
@[expose] public section

/-! Initialized native extraction arithmetic. The full actual PBS run derives
the table constructors, dimensions and raw endpoint/output views. The final
reduction leaves explicit wrong-increment and false-cell events; neither
global source truth nor a security bound is assumed or concluded. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldKeySwitchMeaning (cipher output)
open NativeGoldKeySwitchOutputReduction (cell)
open NativeBlindRotation (Cipher)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def input {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) : NativeGoldKeySwitchWire.Input :=
  (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input
theorem initialized_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    NativeGoldKeySwitchTables.extraction (input ctx prior) = some work.tables ∧
      (input ctx prior).key.config.n.val = 1024 ∧ (input ctx prior).key.config.lwe.val = 728 ∧
      (input ctx prior).accumulator.val.length = 2048 ∧ (input ctx prior).outputA.val.length = 728 := by
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin _ ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ outer.2
  have extraction := NativeGoldKeySwitchExtraction.program_origin _ ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) native.extraction
  exact ⟨extraction.tables,ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed⟩
theorem initialized_layout {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    NativeGoldKeySwitchLayout.Facts (input ctx prior) work.tables NativeGoldPbsPublicInputs.low := by
  have origin := initialized_origin ctx memory world prior reached work progress computed
  obtain ⟨bias,lut,lutAt,biasAt,facts⟩ := NativeGoldKeySwitchLayout.constructed (input ctx prior) work.tables (by omega) origin.1
  have value := NativeGoldNandBias.value _ _ _ (by omega) lutAt biasAt
  simpa only [value.1] using facts
theorem initialized_canonical {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (shape : (input ctx prior).key.config.lwe.val ≤ (input ctx prior).key.config.n.val)
      (nonzero : NeZero (input ctx prior).key.config.n.val),
      letI := nonzero
      ∀ (increment : Cipher goldilocksModulus (input ctx prior).key.config.n.val) (bits levels : ℕ)
        (key : NativeKeySwitch.Key goldilocksModulus (input ctx prior).key.config.n.val levels),
        ∃ (accSize : (input ctx prior).accumulator.val.length = 2*(input ctx prior).key.config.n.val)
          (outSize : (input ctx prior).outputA.val.length = (input ctx prior).key.config.lwe.val),
          output (input ctx prior) outSize ≠ NativeKeySwitch.extract shape
            (CanonicalKeySwitch.switch bits key (NativePBS.bias (cipher _ (input ctx prior).accumulator.val accSize))) →
          increment ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ (input ctx prior).accumulator.val accSize)) false) ∨
            ∃ position, cell (input ctx prior) work.tables increment position ≠ some 0 := by
  have origin := initialized_origin ctx memory world prior reached work progress computed
  have shape : (input ctx prior).key.config.lwe.val ≤ (input ctx prior).key.config.n.val := by omega
  let nonzero : NeZero (input ctx prior).key.config.n.val := ⟨by omega⟩
  refine ⟨shape,nonzero,?_⟩
  intro increment bits levels key
  exact NativeGoldKeySwitchOutputReduction.wrong_canonical_output (input ctx prior) work.tables shape (by omega) origin.1 increment bits key

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning
