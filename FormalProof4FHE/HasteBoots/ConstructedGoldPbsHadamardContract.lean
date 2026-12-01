module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext
public import FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract
@[expose] public section

/-! The native n=1024, lwe=728, eight-bit Gold decomposition determines the
actual arithmetic shape, then successful execution supplies its finite
terminal semantics and native interpolation degrees. This is a gate
contract, not a false-PBS probability or whole-program refinement. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldPbsHadamardContext (Runtime Built construct)
open ConstructedGoldPbsHadamardContext (input)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex factorWord)
open NativeFieldRepresentation (goldValue)
open InputIndexedOracle (World)
open NativeTranscript (Transcript)
open OracleProgram (run)
open scoped BigOperators
noncomputable section

def goldShape : Shape :=
  ⟨19,4,33,⟨List.ofFn (NativeGoldPbsHadamardShape.pairTerm 16 (by decide)) ++
    [NativeGoldPbsHadamardShape.outputTerm 16 (by decide)],by
      change 17 < 2^64
      decide⟩⟩

theorem gold_shape : NativeGoldPbsHadamardShape.build 19 4 16 = some goldShape := rfl

theorem gold_degrees : (NativeGoldPackedZeroPreflight.metadata goldShape).map
    (fun info => (info.degree,info.tailDegree)) = some (14,21) := by decide +kernel

theorem gold_expression (admitted : NativeGoldPackedShape.Admitted goldShape)
    (values : Fin 33 → NativeFields.Goldilocks) :
    PackedSumcheckRound.expression (arity goldShape) (coefficient goldShape) (factorIndex goldShape admitted) values =
      (∑ index : Fin 16, values ⟨2*index.val,by have := index.isLt; omega⟩ *
        values ⟨2*index.val+1,by have := index.isLt; omega⟩) - values 32 := by
  have output : NativeGoldPackedExpressionMeaning.nativeTerm goldShape (16 : Fin 17) =
      NativeGoldPbsHadamardShape.outputTerm 16 (by decide) := by decide +kernel
  have pairValue (index : Fin 16) : coefficient goldShape index.castSucc *
      (∏ position, values (factorIndex goldShape admitted index.castSucc position)) =
      values ⟨2*index.val,by have := index.isLt; omega⟩ *
        values ⟨2*index.val+1,by have := index.isLt; omega⟩ := by
    fin_cases index <;>
      change (1 : NativeFields.Goldilocks) * (∏ position : Fin 2, (_ : NativeFields.Goldilocks)) = _
    all_goals rw [Fin.prod_univ_two,one_mul]; rfl
  have outputValue : coefficient goldShape (16 : Fin 17) *
      (∏ position, values (factorIndex goldShape admitted (16 : Fin 17) position)) = -values 32 := by
    simp only [coefficient,arity,factorIndex,output,NativeGoldPbsHadamardShape.outputTerm,
      NativeGoldArithmetic.neg_value]
    change (-goldValue (1 : NativeFieldRepresentation.GoldWord)) * (∏ position : Fin 1, (_ : NativeFields.Goldilocks)) = _
    rw [Fin.prod_univ_one]
    simp only [NativeFieldRepresentation.goldValue,Fin.val_one,Nat.cast_one,neg_mul,one_mul,neg_inj]
    rfl
  change (∑ term : Fin 17, coefficient goldShape term * ∏ position, values (factorIndex goldShape admitted term position)) = _
  rw [Fin.sum_univ_castSucc,show (Fin.last 16 : Fin 17) = 16 from rfl]
  simp only [pairValue,outputValue,sub_eq_add_neg]

theorem shape (bundle : Bundle) (repetitions : Usize) (evaluationRoots keyRoots : Vector Digest)
    (runtime : Runtime) (built : Built)
    (computed : construct (input bundle 8 repetitions evaluationRoots keyRoots) runtime = some built) :
    built.context.shape = goldShape := by
  have digits := ConstructedGoldPbsHadamardContext.digits_eight bundle repetitions evaluationRoots keyRoots runtime built computed
  have spec := NativeGoldPbsHadamardContext.construct_spec _ runtime built computed
  have pairs : built.pairs = 16 := Fin.ext (by change built.pairs.val = 16; omega)
  have vars : (parameters bundle .evaluations).numVariables = 19 :=
    Fin.ext (ClassicalGoldRoleBundle.stage_geometry bundle .evaluations).1
  have width : (parameters bundle .coefficients).width = 4 :=
    Fin.ext (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).2.1
  have actual := spec.2.2.1
  change NativeGoldPbsHadamardShape.build (parameters bundle .evaluations).numVariables
    (parameters bundle .coefficients).width built.pairs = some built.context.shape at actual
  rw [pairs,vars,width,gold_shape] at actual
  exact (Option.some.inj actual).symm

theorem initialized {Memory : Type} (bundle : Bundle) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) (runtime : Runtime) (built : Built)
    (computed : construct (input bundle 8 repetitions evaluationRoots keyRoots) runtime = some built)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query)
    (parent : Transcript) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program built.context choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done progress)) :
    built.context.shape = goldShape ∧
      ∃ (info : NativeGoldPackedZeroPreflight.Info) (admitted : NativeGoldPackedShape.Admitted built.context.shape)
        (count : built.context.proof.values.val.length = built.context.shape.numFactors.val)
        (widths : ∀ row ∈ built.context.proof.values.val, row.val.length = built.context.shape.width.val)
        (equalitySize : claim.equality.length = built.context.shape.width.val)
        (expectedSize : claim.expected.length = built.context.shape.width.val),
        NativeGoldPackedZeroPreflight.metadata built.context.shape = some info ∧ info.degree = 14 ∧ info.tailDegree = 21 ∧
        PackedZeroTerminal.check (arity built.context.shape) (coefficient built.context.shape) (factorIndex built.context.shape admitted)
          (fun factor lane => goldValue (factorWord built.context.shape built.context.proof.values.val count widths factor lane))
          (NativeGoldPackedTerminalMeaning.fieldVector built.context.shape.width.val claim.equality equalitySize)
          (NativeGoldPackedTerminalMeaning.fieldVector built.context.shape.width.val claim.expected expectedSize) = true := by
  have actualShape := shape bundle repetitions evaluationRoots keyRoots runtime built computed
  obtain ⟨_,info,_,metadata⟩ := NativeGoldRelationPolynomialContract.native_metadata built.context choose memory world prepared machine claim query parent progress executed
  obtain ⟨admitted,count,widths,equalitySize,expectedSize,terminal⟩ :=
    NativeGoldRelationPolynomialContract.terminal built.context choose memory world prepared machine claim query parent progress executed
  have degrees := gold_degrees
  rw [←actualShape,metadata,Option.map_some] at degrees
  have pair := Prod.mk.inj (Option.some.inj degrees)
  exact ⟨actualShape,info,admitted,count,widths,equalitySize,expectedSize,metadata,pair.1,pair.2,terminal⟩

theorem initialized_equation {Memory : Type} (bundle : Bundle) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) (runtime : Runtime) (built : Built)
    (computed : construct (input bundle 8 repetitions evaluationRoots keyRoots) runtime = some built)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query)
    (parent : Transcript) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program built.context choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done progress)) :
    ∃ (count : built.context.proof.values.val.length = 33)
      (widths : ∀ row ∈ built.context.proof.values.val, row.val.length = 4)
      (equalitySize : claim.equality.length = 4) (expectedSize : claim.expected.length = 4),
      ∀ lane : Fin 4,
        ((∑ index : Fin 16,
          goldValue (factorWord goldShape built.context.proof.values.val count widths (⟨2*index.val,by have := index.isLt; omega⟩ : Fin 33) lane) *
          goldValue (factorWord goldShape built.context.proof.values.val count widths (⟨2*index.val+1,by have := index.isLt; omega⟩ : Fin 33) lane)) -
          goldValue (factorWord goldShape built.context.proof.values.val count widths (32 : Fin 33) lane)) *
          NativeGoldPackedTerminalMeaning.fieldVector 4 claim.equality equalitySize lane =
          NativeGoldPackedTerminalMeaning.fieldVector 4 claim.expected expectedSize lane := by
  have actualShape := shape bundle repetitions evaluationRoots keyRoots runtime built computed
  have checked := NativeGoldRelationPolynomialContract.terminal built.context choose memory world prepared machine claim query parent progress executed
  rw [actualShape] at checked
  obtain ⟨admitted,count,widths,equalitySize,expectedSize,terminal⟩ := checked
  have lanes := (PackedZeroTerminal.check_iff _ _ _ _ _ _).mp terminal
  refine ⟨count,widths,equalitySize,expectedSize,?_⟩
  intro lane
  have individual := lanes lane
  have identity := gold_expression admitted (fun factor : Fin 33 =>
    goldValue (factorWord goldShape built.context.proof.values.val count widths factor lane))
  exact (congrArg (fun value => value * NativeGoldPackedTerminalMeaning.fieldVector 4 claim.equality equalitySize lane) identity).symm.trans individual

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract
