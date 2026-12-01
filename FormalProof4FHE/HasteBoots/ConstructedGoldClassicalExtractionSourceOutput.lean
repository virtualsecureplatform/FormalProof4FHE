module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher
public import FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration
@[expose] public section

/-! The corrected output reduction uses the increment determined by the
actual single-PCS source. Wrong opening values become rectangular false
claims on that same source. Original framing, shared hash failure and earlier
source timing remain explicit obligations; no security bound is asserted. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open ConstructedGoldClassicalExtractionOrigin (context)
open ConstructedGoldClassicalExtractionSource (View)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroVerifier (Draw)
open NativeGoldKeySwitchMeaning (cipher output)
open NativeGoldExtractionRecovery (Algebraic)
open NativeBlindRotation (Cipher)
open NativeFields (goldilocksModulus)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def radius := ConstructedGoldArithmeticCalibration.radius .finalCoefficients

def OpeningError {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) {prepared : NativeGoldPcsWorkers.Prepared}
    (view : View dummy ctx memory world prior reached work prepared) : Prop :=
  SingleOpeningRectangularData.claimed (context ctx prior reached work) ≠
    matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
      (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius)

def Coverage {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy ctx memory world prior reached work prepared) : Prop :=
  let native := nativeContext ctx prior reached
  let source := ConstructedGoldClassicalExtractionSource.candidate dummy ctx memory world prior reached work progress computed view radius
  ∃ info, NativeGoldPackedZeroPreflight.metadata (shape native) = some info ∧ info.degree = 14 ∧ info.tailDegree = 21 ∧
    work.machine.inner.rounds.length = 8 ∧ ∃ admitted : Admitted (shape native),
    ∃ draw first claim points,
      ∃ facts : NativeGoldSingleFirstData.Facts world (shape native) native.input.proof.extraction.zero work.machine.inner draw first claim points,
        ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world native.parent (shape native) work.machine.inner equalityDraw points ∧
        ∃ (count : native.input.proof.extraction.zero.first.val.length = (shape native).width.val)
          (widths : ∀ message ∈ native.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
        ∃ (shapeBound : native.input.key.config.lwe.val ≤ native.input.key.config.n.val) (nonzero : NeZero native.input.key.config.n.val),
          letI := nonzero
          ∃ size : 2^work.claim.query.length*(native.input.parameters 0).width.val = 2*native.input.key.config.n.val,
            let increment := NativeGoldExtractionCandidateCipher.increment native work size source
            ∀ (bits levels : ℕ) (key : NativeKeySwitch.Key goldilocksModulus native.input.key.config.n.val levels),
              ∃ (accSize : native.input.accumulator.val.length = 2*native.input.key.config.n.val)
                (outSize : native.input.outputA.val.length = native.input.key.config.lwe.val),
                output native.input outSize ≠ NativeKeySwitch.extract shapeBound
                  (CanonicalKeySwitch.switch bits key (NativePBS.bias (cipher _ native.input.accumulator.val accSize))) →
                increment ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ native.input.accumulator.val accSize)) false) ∨
                  Algebraic native world work info admitted draw first claim points facts count widths source ∨ OpeningError dummy ctx memory world prior reached work view

theorem view_output {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy ctx memory world prior reached work prepared) :
    Coverage dummy ctx memory world prior reached work progress computed view := by
  let native := nativeContext ctx prior reached
  let source := ConstructedGoldClassicalExtractionSource.candidate dummy ctx memory world prior reached work progress computed view radius
  obtain ⟨info,metadata,firstDegree,tailDegree,rounds,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,shapeBound,nonzero,coverage⟩ :=
    ConstructedGoldClassicalExtractionRecovery.initialized_output ctx memory world prior reached work progress computed
  obtain ⟨size,_⟩ := NativeGoldExtractionCandidateCipher.initialized native ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work progress (initialized_native ctx memory world prior reached work progress computed)
  let increment := NativeGoldExtractionCandidateCipher.increment native work size source
  refine ⟨info,metadata,firstDegree,tailDegree,rounds,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,shapeBound,nonzero,size,?_⟩
  dsimp only
  intro bits levels key
  obtain ⟨otherSize,accSize,outSize,reduce⟩ := coverage increment bits levels key
  have same : NativeGoldExtractionCells.candidate native work otherSize increment = source :=
    NativeGoldExtractionCandidateCipher.candidate_increment native work otherSize source
  refine ⟨accSize,outSize,?_⟩
  intro wrong
  rcases reduce wrong with product | algebraic | opening
  · exact Or.inl product
  · right; left
    rw [same] at algebraic
    exact algebraic
  · right; right
    rw [same] at opening
    exact (ConstructedGoldClassicalExtractionSource.wrong_value_iff dummy ctx memory world prior reached work progress computed view radius).mp opening

theorem initialized {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      (¬SingleOpeningAvailability.Framed (context ctx prior reached work) ∨
        NativeRootFamilyLifetime.Bad dummy (run (program ctx memory) world).run.2 ∨
        ∃ view : View dummy ctx memory world prior reached work prepared,
          SourceHistoryOwnerLog.selected (run (program ctx memory) world).run.2 view.context work.terminal.source.root = view.log ∧
          Coverage dummy ctx memory world prior reached work progress computed view) := by
  obtain ⟨prepared,completion,executed,accepted,afterMemory,source⟩ :=
    ConstructedGoldClassicalExtractionSource.initialized dummy ctx memory world prior reached work progress computed
  refine ⟨prepared,completion,executed,accepted,afterMemory,?_⟩
  rcases source with framing | bad | available
  · exact Or.inl framing
  · exact Or.inr (Or.inl bad)
  · obtain ⟨view⟩ := available
    exact Or.inr (Or.inr ⟨view,ConstructedGoldClassicalExtractionSource.selected_log dummy ctx memory world prior reached work view,
      view_output dummy ctx memory world prior reached work progress computed view⟩)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput
