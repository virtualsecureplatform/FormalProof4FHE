module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning
public import FormalProof4FHE.HasteBoots.PackedZeroMixing
@[expose] public section

/-! Special first-round healing in the actual single execution. Honest
polynomials use the original stored equality-point getters. Healing forces
each actual matrix row/challenge pair to hide a nonzero difference family;
it does not force each challenge to be a scalar root. No uniform law on
adaptive transcript coins is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldPackedZeroPreflight (Info)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldSingleFirstData (Facts)
open NativeGoldSingleFirstMeaning (challengeWords equalityPoints)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldPackedFirstReduction (polynomials mixingValue pointValue)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open scoped BigOperators Matrix
noncomputable section

def honest (shape : Shape) (admitted : Admitted shape) (points : List (List GoldWord))
    (count : points.length = shape.width.val) (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1)
    (tables : Fin shape.numFactors.val → Bool → MatrixFold.Cube (shape.numVariables.val-1) → Fin shape.width.val → Goldilocks) :
    Fin shape.width.val → Polynomial Goldilocks :=
  PackedZeroFirst.polynomial (nodes shape admitted) (arity shape) (coefficient shape) (factorIndex shape admitted) tables
    (fun point => PackedEqualityCube.weight (equalityPoints shape points count widths point))

def reducedTables (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points)
    (tables : Fin shape.numFactors.val → Bool → MatrixFold.Cube (shape.numVariables.val-1) → Fin shape.width.val → Goldilocks) :
    (Fin shape.numFactors.val ⊕ Unit) → MatrixFold.Cube (shape.numVariables.val-1) → Fin shape.width.val → Goldilocks :=
  Sum.elim
    (fun factor => MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue shape.width.val first)
      (fun cell => tables factor cell.1 cell.2))
    (fun _ => PackedPublicEquality.mixedTable (equalityPoints shape points facts.equalityCount facts.equalityWidths)
      (mixingValue shape.width.val machine.state.mixing facts.mixingSize))

def SourceIdentity (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (admitted : Admitted shape) (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points) : Prop :=
  ∀ tables, PackedZeroFirst.reduce (honest shape admitted points facts.equalityCount facts.equalityWidths tables)
      (mixingValue shape.width.val machine.state.mixing facts.mixingSize)
      (pointValue shape.width.val (challengeWords shape draw) facts.pointSize) =
    PackedSumcheckExecution.sum (fun term => arity shape term+1) (coefficient shape)
      (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
      (reducedTables world shape proof machine draw first claim points facts tables)

def Recovery (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (info : Info) (admitted : Admitted shape) (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points) (count : proof.first.val.length = shape.width.val)
    (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1) : Prop :=
  ∀ tables,
    let sent := polynomials shape.width.val info.degree proof.first count widths
    let truth := honest shape admitted points facts.equalityCount facts.equalityWidths tables
    let mixing := mixingValue shape.width.val machine.state.mixing facts.mixingSize
    let challenge := pointValue shape.width.val (challengeWords shape draw) facts.pointSize
    ¬PackedZeroFirst.Boundary (nodes shape admitted) truth →
      sent ≠ truth ∧ ∃ component, sent component-truth component ≠ 0 ∧
        (Finset.univ.filter (fun point : Goldilocks => (sent component).eval point = (truth component).eval point)).card ≤ info.degree ∧
        (∀ point, (sent point-truth point).natDegree ≤ info.degree) ∧
        (fieldVector shape.width.val claim facts.claimSize = PackedZeroFirst.reduce truth mixing challenge →
          ∀ lane, PackedZeroMixing.RowHides (fun point => sent point-truth point) (mixing lane,challenge lane))

private theorem source_identity (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (admitted : Admitted shape) (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points)
    (paired : NativeGoldPackedMeaning.pairValue shape.width.val first = PackedSumcheckRound.challengePair (nodes shape admitted)
      (pointValue shape.width.val (challengeWords shape draw) facts.pointSize)) :
    SourceIdentity world shape proof machine admitted draw first claim points facts := by
  intro tables
  funext lane
  change PackedZeroFirst.reduce _ _ _ lane =
    ∑ suffix, PackedSumcheckRound.expression (fun term => arity shape term+1) (coefficient shape)
      (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
      (fun factor => reducedTables world shape proof machine draw first claim points facts tables factor suffix lane)
  rw [honest,PackedZeroFirst.reduce_honest,←paired]
  apply Finset.sum_congr rfl
  intro suffix _
  have values : (fun factor => reducedTables world shape proof machine draw first claim points facts tables factor suffix lane) =
      Sum.elim
        (fun factor => MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue shape.width.val first)
          (fun cell => tables factor cell.1 cell.2) suffix lane)
        (fun _ => PackedPublicEquality.mixedTable (equalityPoints shape points facts.equalityCount facts.equalityWidths)
          (mixingValue shape.width.val machine.state.mixing facts.mixingSize) suffix lane) := by
    funext factor
    cases factor <;> rfl
  rw [values,PackedZeroFirst.reduced_expression]
  rfl

private theorem recovery_of_first (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (info : Info) (metadata : NativeGoldPackedZeroPreflight.metadata shape = some info) (admitted : Admitted shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points) (count : proof.first.val.length = shape.width.val)
    (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1)
    (degree : ∀ point, (polynomials shape.width.val info.degree proof.first count widths point).natDegree ≤ info.degree)
    (boundary : PackedZeroFirst.Boundary (nodes shape admitted) (polynomials shape.width.val info.degree proof.first count widths))
    (reduced : claim.map goldValue = List.ofFn (PackedZeroFirst.reduce (polynomials shape.width.val info.degree proof.first count widths)
      (mixingValue shape.width.val machine.state.mixing facts.mixingSize)
      (pointValue shape.width.val (challengeWords shape draw) facts.pointSize))) :
    Recovery world shape proof machine info admitted draw first claim points facts count widths := by
  classical
  intro tables
  dsimp only
  intro detected
  have different := PackedZeroFirst.boundary_distinct _ _ _ boundary detected
  have nonzero : ∃ component, polynomials shape.width.val info.degree proof.first count widths component -
      honest shape admitted points facts.equalityCount facts.equalityWidths tables component ≠ 0 := by
    by_contra missing
    push Not at missing
    apply different
    funext component
    exact sub_eq_zero.mp (missing component)
  obtain ⟨component,nonzero⟩ := nonzero
  have schema := NativeGoldPackedPolynomialSchema.metadata_schema shape info metadata
  have truthfulDegree (point : Fin shape.width.val) :
      (honest shape admitted points facts.equalityCount facts.equalityWidths tables point).natDegree ≤ info.degree :=
    (NativeGoldPackedPolynomialSchema.first_degree shape admitted tables
      (fun index => PackedEqualityCube.weight (equalityPoints shape points facts.equalityCount facts.equalityWidths index)) point).trans
      (le_of_eq schema.2.2.1.symm)
  refine ⟨different,component,nonzero,
    PackedSumcheckProbability.agreement_card _ _ info.degree (sub_ne_zero.mp nonzero) (degree component) (truthfulDegree component),
    fun point => (Polynomial.natDegree_sub_le _ _).trans (max_le (degree point) (truthfulDegree point)),?_⟩
  intro healed lane
  have output : fieldVector shape.width.val claim facts.claimSize =
      PackedZeroFirst.reduce (polynomials shape.width.val info.degree proof.first count widths)
        (mixingValue shape.width.val machine.state.mixing facts.mixingSize)
        (pointValue shape.width.val (challengeWords shape draw) facts.pointSize) :=
    List.ofFn_injective ((NativeGoldSingleRoundMeaning.fieldVector_rebuild _ _ _).trans reduced)
  have equal := (congrFun output lane).symm.trans (congrFun healed lane)
  simpa only [PackedZeroMixing.RowHides,Polynomial.eval_sub,mul_sub,Finset.sum_sub_distrib,sub_eq_zero,PackedZeroFirst.reduce] using equal

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : Admitted shape,
      NativeGoldSingleFirstMeaning.Contract world shape proof machine info admitted ∧
      ∃ draw first claim points, ∃ facts : Facts world shape proof machine draw first claim points,
        ∃ (count : proof.first.val.length = shape.width.val)
          (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1),
          SourceIdentity world shape proof machine admitted draw first claim points facts ∧
          Recovery world shape proof machine info admitted draw first claim points facts count widths := by
  obtain ⟨info,metadata,admitted,contract⟩ := NativeGoldSingleFirstMeaning.initialized parent shape proof fuel world output finished
  refine ⟨info,metadata,admitted,contract,?_⟩
  obtain ⟨draw,first,claim,points,facts,count,widths,degree,boundary,reduced,paired⟩ := contract
  exact ⟨draw,first,claim,points,facts,count,widths,
    source_identity world shape proof _ admitted draw first claim points facts paired,
    recovery_of_first world shape proof _ info metadata admitted draw first claim points facts count widths degree boundary reduced⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing
