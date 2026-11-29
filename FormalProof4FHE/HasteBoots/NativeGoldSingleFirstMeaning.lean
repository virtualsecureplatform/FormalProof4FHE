module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData
public import FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality
@[expose] public section

/-! The actual initialized special first phase supplies the checked family
of polynomials, its native zero boundary, its real mixing reduction and its
actual first query matrix. All coefficients are original checked getters. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldPackedZeroPreflight (Info)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldSingleFirstData (Facts)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeGoldPackedFirstReduction (polynomials mixingValue pointValue)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def challengeWords (shape : Shape) (draw : Draw) : List GoldWord :=
  (draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)

def equalityPoints (shape : Shape) (points : List (List GoldWord)) (count : points.length = shape.width.val)
    (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1) :
    Fin shape.width.val → Fin (shape.numVariables.val-1) → Goldilocks :=
  fun point coordinate => goldValue (NativeGoldPackedZeroPublicFactor.pointWords shape.width.val
    (shape.numVariables.val-1) points count widths point coordinate)

def Contract (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (info : Info) (admitted : Admitted shape) : Prop :=
  ∃ draw first claim points, ∃ facts : Facts world shape proof machine draw first claim points,
    ∃ (count : proof.first.val.length = shape.width.val)
      (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1),
      let sent := polynomials shape.width.val info.degree proof.first count widths
      let mixing := mixingValue shape.width.val machine.state.mixing facts.mixingSize
      let challenge := pointValue shape.width.val (challengeWords shape draw) facts.pointSize
      (∀ point, (sent point).natDegree ≤ info.degree) ∧ PackedZeroFirst.Boundary (nodes shape admitted) sent ∧
        claim.map goldValue = List.ofFn (PackedZeroFirst.reduce sent mixing challenge) ∧
        NativeGoldPackedMeaning.pairValue shape.width.val first = PackedSumcheckRound.challengePair (nodes shape admitted) challenge

theorem mixing_getters (width : ℕ) (values : List GoldWord) (size : values.length = width*width) :
    mixingValue width values size =
      fun row column => goldValue (NativeGoldPackedZeroPublicFactor.mixingWords width values size row column) := by
  funext row column
  have address : row.val*width+column.val = (finProdFinEquiv (row,column)).val := by
    change row.val*width+column.val = column.val+width*row.val
    ac_rfl
  simp only [mixingValue,NativeGoldPackedZeroPublicFactor.mixingWords,NativeGoldPackedZeroPublicFactor.coordinates]
  congr 1
  have same : (⟨row.val*width+column.val,by rw [size]; exact NativeGoldMatrixMeaning.address_bound width row column⟩ : Fin values.length) =
      ⟨(finProdFinEquiv (row,column)).val,by rw [size]; exact (finProdFinEquiv (row,column)).isLt⟩ := Fin.ext address
  simpa only [List.get_eq_getElem] using congrArg (fun index : Fin values.length => values.get index) same

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
      ∃ admitted : Admitted shape, Contract world shape proof (execute shape proof fuel (initial parent shape proof) world).1.inner info admitted := by
  obtain ⟨bound,info,begun,draw,first,claim,points,facts⟩ := NativeGoldSingleFirstData.initialized parent shape proof fuel world output finished
  have begin := NativeGoldSingleZeroWire.begin_spec parent bound shape proof info begun
  have actual := NativeGoldPackedZeroPreflight.metadata_spec shape info begin.1
  have admitted := (NativeGoldPackedPolynomialSchema.metadata_schema shape info begin.1).1
  obtain ⟨degree,validated,count,widths,degrees,boundary⟩ := NativeGoldPackedChecks.first_contract shape proof.first begin.2.1
  have sameDegree := Option.some.inj (actual.1.symm.trans validated)
  subst degree
  have small : info.degree < goldilocksModulus := by
    have bound := (NativeGoldPackedShape.validated_degree shape info.degree actual.1).2.1
    omega
  have reduction := NativeGoldPackedFirstReduction.initial_value shape.width.val info.degree proof.first count widths small
    _ _ facts.mixingSize facts.pointSize
  rw [facts.reduced,Option.map_some] at reduction
  have valid := NativeGoldPackedZeroDimensions.challenge_valid _ first facts.paired
  rw [facts.pointSize] at valid
  have squareFits := (NativeGoldMatrix.validate_iff first.zero shape.width.val).mp valid.1 |>.2.2.1
  have paired := NativeGoldPackedChallengeMeaning.semantic shape.width.val
    (NativeGoldSingleRoundMeaning.wordVector shape.width.val (challengeWords shape draw) facts.pointSize)
    admitted.1 squareFits (NativeGoldPackedPolynomialSchema.node_capacity shape admitted) first
    (by rw [NativeGoldSingleRoundMeaning.wordVector_rebuild shape.width.val (challengeWords shape draw) facts.pointSize]; exact facts.paired)
  exact ⟨info,begin.1,admitted,draw,first,claim,points,facts,count,widths,degrees,boundary,Option.some.inj reduction,paired⟩

end FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning
