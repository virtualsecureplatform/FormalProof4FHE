module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionCells
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening
@[expose] public section

/-! The actual complete PBS run covers a wrong corrected output by an
incorrect increment, a nonzero extraction relation with its accepted terminal
equation, or a wrong opening value. The latter belongs to the executed single
PCS call on the original coefficient source. No probability bound is claimed. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldKeySwitchMeaning (cipher output)
open NativeGoldExtractionObligations (Nonvanishing TerminalEquation WrongValue)
open NativeGoldExtractionCells (candidate)
open NativeBlindRotation (Cipher)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def nativeContext {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) :=
  NativeGoldKeySwitchProgram.extractionContext (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior) reached

theorem initialized_native {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldKeySwitchExtraction.program (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single
      reached.completed.batches.memory) world).run.1 = .verification work (.done progress) := by
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin _ ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ outer.2
  exact native.extraction

theorem initialized_dimensions {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    work.claim.query.length = 9 ∧ ((nativeContext ctx prior reached).input.parameters 0).width.val = 4 ∧
      work.tables.1.values.length = 2048 ∧ work.tables.2.values.length = 2048 := by
  let context := nativeContext ctx prior reached
  have executed := initialized_native ctx memory world prior reached work progress computed
  have origin := NativeGoldKeySwitchExtraction.program_origin context ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) executed
  have prepared := NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ origin.terminal
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,maskAt,_⟩ := NativeGoldKeySwitchWrites.extraction_origin context.input work.tables origin.tables
  have mask := NativeGoldKeySwitchTables.checked_spec _ _ _ _ maskAt
  have domain := NativeGoldPackedFoldQuery.domain _ _ _ prepared.1
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have vars : (context.input.parameters 0).numVariables.val = 9 := geometry.1
  have width : (context.input.parameters 0).width.val = 4 := geometry.2.1
  have sizes := NativeGoldExtractionCells.initialized_size context ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work progress executed
  have dimensions := ConstructedGoldClassicalExtractionMeaning.initialized_origin ctx memory world prior reached work progress computed
  have n : context.input.key.config.n.val = 1024 := dimensions.2.1
  exact ⟨domain.2.1.trans (mask.1.trans vars),width,by omega,by omega⟩

theorem initialized_events {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (shape : (nativeContext ctx prior reached).input.key.config.lwe.val ≤ (nativeContext ctx prior reached).input.key.config.n.val)
      (nonzero : NeZero (nativeContext ctx prior reached).input.key.config.n.val),
      letI := nonzero
      ∀ (increment : Cipher goldilocksModulus (nativeContext ctx prior reached).input.key.config.n.val) (bits levels : ℕ)
        (key : NativeKeySwitch.Key goldilocksModulus (nativeContext ctx prior reached).input.key.config.n.val levels),
        ∃ (size : 2^work.claim.query.length*((nativeContext ctx prior reached).input.parameters 0).width.val = 2*(nativeContext ctx prior reached).input.key.config.n.val)
          (accSize : (nativeContext ctx prior reached).input.accumulator.val.length = 2*(nativeContext ctx prior reached).input.key.config.n.val)
          (outSize : (nativeContext ctx prior reached).input.outputA.val.length = (nativeContext ctx prior reached).input.key.config.lwe.val),
          output (nativeContext ctx prior reached).input outSize ≠ NativeKeySwitch.extract shape
            (CanonicalKeySwitch.switch bits key (NativePBS.bias (cipher _ (nativeContext ctx prior reached).input.accumulator.val accSize))) →
          increment ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ (nativeContext ctx prior reached).input.accumulator.val accSize)) false) ∨
            (Nonvanishing (nativeContext ctx prior reached) work (candidate (nativeContext ctx prior reached) work size increment) ∧
              TerminalEquation (nativeContext ctx prior reached) work (candidate (nativeContext ctx prior reached) work size increment)) ∨
            WrongValue (nativeContext ctx prior reached) work (candidate (nativeContext ctx prior reached) work size increment) := by
  let context := nativeContext ctx prior reached
  have origin := ConstructedGoldClassicalExtractionMeaning.initialized_origin ctx memory world prior reached work progress computed
  have n : context.input.key.config.n.val = 1024 := origin.2.1
  have lwe : context.input.key.config.lwe.val = 728 := origin.2.2.1
  have shape : context.input.key.config.lwe.val ≤ context.input.key.config.n.val := by omega
  let nonzero : NeZero context.input.key.config.n.val := ⟨by omega⟩
  refine ⟨shape,nonzero,?_⟩
  intro increment bits levels key
  exact NativeGoldExtractionCells.coverage context ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory world work progress
    (initialized_native ctx memory world prior reached work progress computed) shape (by omega) increment bits key

theorem initialized_opening {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
      progress.receipts = [receipt] ∧ progress.parent = receipt.after ∧ progress.memory = receipt.completion.pool.memory ∧
      receipt.before = work.machine.inner.state.transcript ∧ receipt.memory = reached.completed.batches.memory ∧
      receipt.call.index = 0 ∧ receipt.call.source = work.terminal.source ∧
      receipt.call.source.parameters = ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 11 ∧
      ctx.proof.coefficients.val[reached.product.front.bound.digits.val]? = some receipt.call.source.root ∧
      receipt.call.query = work.terminal.query ∧ receipt.call.query.models = work.claim.query ∧
      receipt.call.value = ctx.proof.extraction.value ∧ receipt.call.opening = ctx.proof.extraction.opening ∧
      NativeGoldRelationOpenings.Checked (nativeContext ctx prior reached).tables (nativeContext ctx prior reached).fieldFuel
        ctx.monomial.accumulator.radix.ntt.single (nativeContext ctx prior reached).workerFuel world receipt := by
  exact NativeGoldExtractionOpening.initialized (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work progress (initialized_native ctx memory world prior reached work progress computed)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations
