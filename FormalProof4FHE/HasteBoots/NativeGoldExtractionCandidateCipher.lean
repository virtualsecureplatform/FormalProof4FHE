module
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionCells
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
@[expose] public section

/-! A fixed bounded extraction source determines one candidate increment.
The complete scalar/cube/lane bijection is inverted without dropping cells,
changing the source or choosing a second decoder. This is an analysis view,
not extraction of committed tables for application knowledge. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher
open NativeGoldKeySwitchExtraction (Context Work)
open NativeGoldKeySwitchMeaning (address address_bound)
open NativeGoldExtractionCells (coordinates candidate)
open NativeGoldRelationOpenings (Progress)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def ofFlat (n : ℕ) (row : Fin (2*n) → Goldilocks) : Cipher goldilocksModulus n :=
  fun half index => row ⟨address n half index,address_bound n half index⟩
theorem flat_ofFlat (n : ℕ) (row : Fin (2*n) → Goldilocks) (position : Fin (2*n)) :
    NativeGoldKeySwitchOutputReduction.flat n (ofFlat n row) position = row position := by
  unfold NativeGoldKeySwitchOutputReduction.flat
  split
  · rename_i inside
    apply congrArg row
    apply Fin.ext
    simp only [address,Bool.false_eq_true,ite_false,Nat.zero_add]
  · rename_i outside
    apply congrArg row
    apply Fin.ext
    simp only [address,ite_true]
    omega

def increment (ctx : Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (source : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) :
    Cipher goldilocksModulus ctx.input.key.config.n.val :=
  ofFlat ctx.input.key.config.n.val (fun position =>
    let cell := (coordinates ctx work size).symm position
    source cell.1 cell.2)
theorem candidate_increment (ctx : Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (source : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) :
    candidate ctx work size (increment ctx work size source) = source := by
  funext position lane
  unfold candidate increment
  rw [flat_ofFlat]
  exact congrArg (fun cell => source cell.1 cell.2) ((coordinates ctx work size).symm_apply_apply (position,lane))

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val,
      ∀ source, candidate ctx work size (increment ctx work size source) = source :=
  ⟨(NativeGoldExtractionCells.initialized_size ctx single memory world work progress computed).1,candidate_increment ctx work _⟩

def TableCoverage (ctx : Context) [NeZero ctx.input.key.config.n.val] (world : World) (work : Work)
    (shape : ctx.input.key.config.lwe.val ≤ ctx.input.key.config.n.val)
    {width arity : ℕ} (tableCube : MatrixFold.Cube arity → Fin width → Goldilocks)
    (bits : ℕ) {levels : ℕ} (key : NativeKeySwitch.Key goldilocksModulus ctx.input.key.config.n.val levels) : Prop :=
  ∃ (source : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks)
      (size : 2 ^ work.claim.query.length * (ctx.input.parameters 0).width.val = 2 * ctx.input.key.config.n.val)
      (accSize : ctx.input.accumulator.val.length = 2 * ctx.input.key.config.n.val)
      (outSize : ctx.input.outputA.val.length = ctx.input.key.config.lwe.val),
      HEq source tableCube ∧
      let proposed := increment ctx work size source
      NativeGoldKeySwitchMeaning.output ctx.input outSize ≠ NativeKeySwitch.extract shape
        (CanonicalKeySwitch.switch bits key (NativePBS.bias (NativeGoldKeySwitchMeaning.cipher _ ctx.input.accumulator.val accSize))) →
      proposed ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (NativeGoldKeySwitchMeaning.cipher _ ctx.input.accumulator.val accSize)) false) ∨
      NativeGoldExtractionRecovery.AlgebraicEvent ctx world work source

/-- A table realizing the accepted PCS claim determines a candidate
increment. Wrong output then requires a wrong increment or an algebraic
error in the original ZeroCheck. -/
theorem table_coverage {Memory : Type} (ctx : Context) [NeZero ctx.input.key.config.n.val]
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress))
    (shape : ctx.input.key.config.lwe.val ≤ ctx.input.key.config.n.val) (large : 2 ≤ ctx.input.key.config.n.val)
    (late : NativeGoldPcsExecution.Context) (lateWork : NativeGoldPcsWorkers.Prepared)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (origin : CacheBackedSingleOpening.Origin late)
    (view : SingleOpeningRectangularAcceptance.View dummy late world lateWork history origin)
    (width : late.parameters.width.val = (ctx.input.parameters 0).width.val)
    (models : late.query.models = work.claim.query)
    (claimed : late.claimed = ctx.input.proof.extraction.value)
    (table : Fin (2 ^ late.parameters.leftVariables.val) → Fin late.parameters.code.messageLength.val →
      Fin late.parameters.width.val → Goldilocks)
    (agrees : SingleOpeningRectangularData.claimed late =
      matrixEvaluation (SingleOpeningRectangularData.left late world lateWork view.prepared)
        (SingleOpeningRectangularData.right late world lateWork view.prepared) table)
    (bits : ℕ) {levels : ℕ} (key : NativeKeySwitch.Key goldilocksModulus ctx.input.key.config.n.val levels) :
    TableCoverage ctx world work shape (NativeGoldSingleSourceMeaning.View.tableCube view table) bits key := by
  let nativeCube := NativeGoldSingleSourceMeaning.View.tableCube view table
  let P (w : ℕ) (pairs : List NativeGoldCoefficientsQuery.Pair) :=
    ∃ source : MatrixFold.Cube pairs.length → Fin w → Goldilocks, HEq source nativeCube ∧
      late.claimed.val.map NativeFieldRepresentation.goldValue =
        List.ofFn ((NativeGoldPackedFoldQuery.query w pairs).fold source)
  have raw : P late.parameters.width.val late.query.models :=
    ⟨nativeCube, HEq.rfl, NativeGoldSingleSourceMeaning.View.claim_words_eq_fold view table agrees⟩
  have aligned : P (ctx.input.parameters 0).width.val work.claim.query := by
    rw [← width, ← models]
    exact raw
  obtain ⟨source, sameCube, folded⟩ := aligned
  have correct : ¬ NativeGoldExtractionObligations.WrongValue ctx work source := by
    unfold NativeGoldExtractionObligations.WrongValue
    rw [← claimed]
    exact not_not_intro folded
  let size := (NativeGoldExtractionCells.initialized_size ctx single memory world work progress computed).1
  obtain ⟨otherSize, accSize, outSize, reduce⟩ := NativeGoldExtractionCells.coverage ctx single memory world
    work progress computed shape large (increment ctx work size source) bits key
  refine ⟨source, size, accSize, outSize, sameCube, ?_⟩
  dsimp only
  intro wrong
  have outcome := reduce wrong
  rw [candidate_increment ctx work size source] at outcome
  exact outcome.imp id (fun either =>
    NativeGoldExtractionRecovery.algebraic_of_matched ctx single memory world work progress computed
      source (either.resolve_right correct).1 correct)

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher
