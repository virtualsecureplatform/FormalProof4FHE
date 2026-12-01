module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery
@[expose] public section

/-! Complete initialized PBS extraction reduces to actual equality, first
mixing, tail-root or original PCS-value events. Production dimensions derive
degrees fourteen and twenty-one and eight original tail rounds. Candidate
increments and key rows remain analysis objects quantified in the conclusion.
No adaptive oracle probability or attacker-work bound is asserted here. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroVerifier (Draw)
open NativeGoldExtractionRecovery (Algebraic)
open NativeGoldExtractionObligations (Nonvanishing WrongValue)
open NativeGoldExtractionCells (candidate)
open NativeGoldKeySwitchMeaning (cipher output)
open NativeBlindRotation (Cipher)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem degrees (ctx : NativeGoldKeySwitchExtraction.Context) (width : (shape ctx).width.val = 4)
    (info : NativeGoldPackedZeroPreflight.Info) (metadata : NativeGoldPackedZeroPreflight.metadata (shape ctx) = some info) :
    info.degree = 14 ∧ info.tailDegree = 21 := by
  have schema := NativeGoldPackedPolynomialSchema.metadata_schema (shape ctx) info metadata
  have original : NativeGoldPackedShape.maxArity (shape ctx) = 2 := rfl
  have built := NativeGoldPackedZeroPreflight.metadata_spec (shape ctx) info metadata
  have reduced := NativeGoldPackedZeroPreflight.reduced_spec (shape ctx) info.reduced built.2.2.1
  have lengths := congrArg (fun terms : List (GoldWord × List NativeUsizeMessage.Usize) => terms.map (fun term => term.2.length)) reduced.2.2.2
  simp only [List.map_map,Function.comp_def] at lengths
  change info.reduced.terms.val.map (fun term => term.2.val.length) = [3,2] at lengths
  have tailArity : NativeGoldPackedShape.maxArity info.reduced = 3 := by
    have maximum := congrArg (fun arities => arities.foldr max 0) lengths
    unfold NativeGoldPackedShape.maxArity
    calc
      _ = ([3,2] : List ℕ).foldr max 0 := by simpa only [List.foldr_map,Function.comp_def] using maximum
      _ = 3 := rfl
  have first := schema.2.2.1
  have tail := schema.2.2.2.1
  rw [NativeGoldPackedShape.roundDegree,original,width] at first
  rw [NativeGoldPackedShape.roundDegree,tailArity,reduced.2.1,width] at tail
  exact ⟨first,tail⟩

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let context := nativeContext ctx prior reached
    ∃ info, NativeGoldPackedZeroPreflight.metadata (shape context) = some info ∧ info.degree = 14 ∧ info.tailDegree = 21 ∧
      work.machine.inner.rounds.length = 8 ∧ ∃ admitted : Admitted (shape context),
      ∃ draw first claim points,
        ∃ facts : NativeGoldSingleFirstData.Facts world (shape context) context.input.proof.extraction.zero work.machine.inner draw first claim points,
          ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world context.parent (shape context) work.machine.inner equalityDraw points ∧
          ∃ (count : context.input.proof.extraction.zero.first.val.length = (shape context).width.val)
            (widths : ∀ message ∈ context.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
            ∀ source, Nonvanishing context work source →
              Algebraic context world work info admitted draw first claim points facts count widths source ∨ WrongValue context work source := by
  let context := nativeContext ctx prior reached
  have executed := initialized_native ctx memory world prior reached work progress computed
  obtain ⟨info,metadata,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,recover⟩ :=
    NativeGoldExtractionRecovery.initialized context ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory world work progress executed
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have width : (shape context).width.val = 4 := geometry.2.1
  have variablesCount : (shape context).numVariables.val = 9 := geometry.1
  have degree := degrees context width info metadata
  have origin := NativeGoldKeySwitchExtraction.program_origin context ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) executed
  have finished : (NativeGoldSingleZeroVerifier.execute (shape context) context.input.proof.extraction.zero context.zeroFuel
      (NativeGoldSingleZeroVerifier.initial context.parent (shape context) context.input.proof.extraction.zero) world).1.inner.control = .finished [work.claim] := by
    rw [←origin.machine]
    exact origin.finished
  have actualFacts : NativeGoldSingleFirstData.Facts world (shape context) context.input.proof.extraction.zero
      (NativeGoldSingleZeroVerifier.execute (shape context) context.input.proof.extraction.zero context.zeroFuel
        (NativeGoldSingleZeroVerifier.initial context.parent (shape context) context.input.proof.extraction.zero) world).1.inner draw first claim points := by
    rw [←origin.machine]
    exact facts
  have rounds := NativeGoldSingleFirstTailSource.round_count context.parent (shape context) context.input.proof.extraction.zero context.zeroFuel world
    [work.claim] finished draw first claim points actualFacts
  rw [←origin.machine,variablesCount] at rounds
  exact ⟨info,metadata,degree.1,degree.2,rounds,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,recover⟩

theorem initialized_output {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let context := nativeContext ctx prior reached
    ∃ info, NativeGoldPackedZeroPreflight.metadata (shape context) = some info ∧ info.degree = 14 ∧ info.tailDegree = 21 ∧
      work.machine.inner.rounds.length = 8 ∧ ∃ admitted : Admitted (shape context),
      ∃ draw first claim points,
        ∃ facts : NativeGoldSingleFirstData.Facts world (shape context) context.input.proof.extraction.zero work.machine.inner draw first claim points,
          ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world context.parent (shape context) work.machine.inner equalityDraw points ∧
          ∃ (count : context.input.proof.extraction.zero.first.val.length = (shape context).width.val)
            (widths : ∀ message ∈ context.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
          ∃ (shapeBound : context.input.key.config.lwe.val ≤ context.input.key.config.n.val) (nonzero : NeZero context.input.key.config.n.val),
            letI := nonzero
            ∀ (increment : Cipher goldilocksModulus context.input.key.config.n.val) (bits levels : ℕ)
              (key : NativeKeySwitch.Key goldilocksModulus context.input.key.config.n.val levels),
              ∃ (size : 2^work.claim.query.length*(context.input.parameters 0).width.val = 2*context.input.key.config.n.val)
                (accSize : context.input.accumulator.val.length = 2*context.input.key.config.n.val)
                (outSize : context.input.outputA.val.length = context.input.key.config.lwe.val),
                output context.input outSize ≠ NativeKeySwitch.extract shapeBound
                  (CanonicalKeySwitch.switch bits key (NativePBS.bias (cipher _ context.input.accumulator.val accSize))) →
                increment ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ context.input.accumulator.val accSize)) false) ∨
                  Algebraic context world work info admitted draw first claim points facts count widths (candidate context work size increment) ∨
                  WrongValue context work (candidate context work size increment) := by
  let context := nativeContext ctx prior reached
  obtain ⟨info,metadata,firstDegree,tailDegree,rounds,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,recover⟩ :=
    initialized ctx memory world prior reached work progress computed
  have origin := ConstructedGoldClassicalExtractionMeaning.initialized_origin ctx memory world prior reached work progress computed
  have n : context.input.key.config.n.val = 1024 := origin.2.1
  have lwe : context.input.key.config.lwe.val = 728 := origin.2.2.1
  have shapeBound : context.input.key.config.lwe.val ≤ context.input.key.config.n.val := by omega
  let nonzero : NeZero context.input.key.config.n.val := ⟨by omega⟩
  refine ⟨info,metadata,firstDegree,tailDegree,rounds,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,shapeBound,nonzero,?_⟩
  intro increment bits levels key
  obtain ⟨size,accSize,outSize,coverage⟩ := NativeGoldExtractionCells.coverage context ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work progress (initialized_native ctx memory world prior reached work progress computed) shapeBound (by omega) increment bits key
  refine ⟨size,accSize,outSize,?_⟩
  intro wrong
  rcases coverage wrong with product | algebra | opening
  · exact Or.inl product
  · exact Or.inr (recover _ algebra.1)
  · exact Or.inr (Or.inr opening)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery
