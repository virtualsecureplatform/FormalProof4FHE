module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection
@[expose] public section

/-! Deterministic composition of the three native algebraic failure modes.
A false original relation with a truthful terminal must miss at the actual
equality points, hide in the actual first mixing rows, or heal at an original
tail round. Candidate tables stay fixed through every preceding fold. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Machine Draw Subclaim)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldSingleFirstData (Facts)
open NativeGoldSingleFirstMeaning (equalityPoints challengeWords)
open NativeGoldPackedFirstReduction (polynomials mixingValue pointValue)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldSingleFirstTailSource (reduced Terminal)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
noncomputable section

def EqualityMiss (shape : Shape) (admitted : Admitted shape) (points : List (List GoldWord))
    (count : points.length = shape.width.val) (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) : Prop :=
  ∃ bit lane,
    let slice := NativeGoldSingleEqualityDetection.slice shape admitted
      (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source) bit lane
    (∃ cell, slice cell ≠ 0) ∧ MvPolynomial.MLE slice ≠ 0 ∧
      (MvPolynomial.MLE slice).totalDegree ≤ shape.numVariables.val-1 ∧
      ∀ point, MvPolynomial.eval (equalityPoints shape points count widths point) (MvPolynomial.MLE slice) = 0

def FirstHiding (world : World) (shape : Shape) (proof : Instance) (machine : Machine)
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted shape) (draw : Draw) (first : Pair)
    (claim : List GoldWord) (points : List (List GoldWord)) (facts : Facts world shape proof machine draw first claim points)
    (count : proof.first.val.length = shape.width.val) (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) : Prop :=
  let sent := polynomials shape.width.val info.degree proof.first count widths
  let truth := NativeGoldSingleFirstHealing.honest shape admitted points facts.equalityCount facts.equalityWidths
    (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source)
  ∃ component, sent component-truth component ≠ 0 ∧
    (Finset.univ.filter (fun point : Goldilocks => (sent component).eval point = (truth component).eval point)).card ≤ info.degree ∧
    (∀ point, (sent point-truth point).natDegree ≤ info.degree) ∧
    ∀ lane, PackedZeroMixing.RowHides (fun point => sent point-truth point)
      (mixingValue shape.width.val machine.state.mixing facts.mixingSize lane,
        pointValue shape.width.val (challengeWords shape draw) facts.pointSize lane)

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished output) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : Admitted shape,
      ∃ draw first claim points, ∃ facts : Facts world shape proof machine draw first claim points,
        ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world parent shape machine equalityDraw points ∧
        ∃ (count : proof.first.val.length = shape.width.val) (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1),
          ∀ source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks,
            ¬PackedZeroFirst.Vanishes (arity shape) (coefficient shape) (factorIndex shape admitted)
              (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source) →
            Terminal world shape proof machine admitted draw first claim points facts source →
            EqualityMiss shape admitted points facts.equalityCount facts.equalityWidths source ∨
              FirstHiding world shape proof machine info admitted draw first claim points facts count widths source ∨
              NativeGoldSingleTailRecovery.RootEvent world shape proof machine info admitted
                (reduced world shape proof machine draw first claim points facts source) := by
  classical
  obtain ⟨info,metadata,admitted,_,draw,first,claim,points,facts,count,widths,identity,recovery⟩ :=
    NativeGoldSingleFirstHealing.initialized parent shape proof fuel world output finished
  obtain ⟨equalityDraw,oldPoints,equalityFacts⟩ := NativeGoldSingleEqualityData.initialized parent shape proof fuel world output finished
  have samePoints : oldPoints = points := (List.cons.inj (equalityFacts.stored.symm.trans facts.equalities)).1
  subst oldPoints
  refine ⟨info,metadata,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,?_⟩
  intro source wrong terminal
  let original := NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source
  by_cases boundary : PackedZeroFirst.Boundary (nodes shape admitted)
      (NativeGoldSingleFirstHealing.honest shape admitted points facts.equalityCount facts.equalityWidths original)
  · exact Or.inl (NativeGoldSingleEqualityDetection.miss_of_points shape admitted points facts.equalityCount facts.equalityWidths original wrong boundary)
  · right
    by_cases truthful : NativeGoldTailSource.Truth (fun term => arity shape term+1) (coefficient shape)
        (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) shape.width.val (shape.numVariables.val-1)
        (reduced world shape proof _ draw first claim points facts source) [claim]
    · left
      obtain ⟨_,component,nonzero,card,degrees,heals⟩ := recovery original boundary
      refine ⟨component,nonzero,card,degrees,heals ?_⟩
      have value := (NativeGoldTailSource.truth_single _ _ _ _ _ _ _).mp truthful
      apply List.ofFn_injective
      exact (NativeGoldSingleRoundMeaning.fieldVector_rebuild _ _ _).trans
        (value.trans (congrArg List.ofFn (NativeGoldSingleFirstTailSource.first_sum world shape proof _ admitted draw first claim points facts identity source)))
    · right
      have rounds := NativeGoldSingleFirstTailSource.round_count parent shape proof fuel world output finished draw first claim points facts
      have falseInitial : ¬NativeGoldTailSource.Truth (fun term => arity shape term+1) (coefficient shape)
          (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) shape.width.val
          (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.rounds.length
          (reduced world shape proof _ draw first claim points facts source) [claim] := by
        rw [rounds]
        exact truthful
      have crossing := NativeGoldSingleTailCrossing.chain_crossing _ _ _ _ _ 0 _ _ _ facts.chain
        (reduced world shape proof _ draw first claim points facts source) falseInitial terminal
      exact NativeGoldSingleTailRecovery.recover parent shape proof fuel world output finished info metadata admitted _ crossing

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery
