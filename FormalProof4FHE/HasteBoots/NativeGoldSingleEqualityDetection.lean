module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing
@[expose] public section

/-! A deterministic detection witness at the actual equality-point draw.
If honest first polynomials miss a nonzero original constraint slice, one
nonzero multilinear extension of degree at most the native tail dimension
vanishes at every actual point. No uniform law on adaptive oracle outputs
is assumed, and no independent polynomial certificate enters the endpoint. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldSingleFirstMeaning (equalityPoints)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open scoped BigOperators
noncomputable section

def slice (shape : Shape) (admitted : Admitted shape)
    (tables : Fin shape.numFactors.val → Bool → MatrixFold.Cube (shape.numVariables.val-1) → Fin shape.width.val → Goldilocks)
    (bit : Bool) (lane : Fin shape.width.val) : PackedZeroEquality.Cell (shape.numVariables.val-1) → Goldilocks :=
  fun cell => PackedSumcheckRound.expression (arity shape) (coefficient shape) (factorIndex shape admitted)
    (fun factor => tables factor bit ((PackedEqualityCube.bits (shape.numVariables.val-1)).symm cell) lane)

def Miss (shape : Shape) (admitted : Admitted shape) (points : List (List GoldWord))
    (count : points.length = shape.width.val) (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1) : Prop :=
  ∀ tables : Fin shape.numFactors.val → Bool → MatrixFold.Cube (shape.numVariables.val-1) → Fin shape.width.val → Goldilocks,
    ¬PackedZeroFirst.Vanishes (arity shape) (coefficient shape) (factorIndex shape admitted) tables →
      PackedZeroFirst.Boundary (nodes shape admitted)
        (NativeGoldSingleFirstHealing.honest shape admitted points count widths tables) →
      ∃ bit lane,
        (∃ cell, slice shape admitted tables bit lane cell ≠ 0) ∧
        MvPolynomial.MLE (slice shape admitted tables bit lane) ≠ 0 ∧
        (MvPolynomial.MLE (slice shape admitted tables bit lane)).totalDegree ≤ shape.numVariables.val-1 ∧
        ∀ point, MvPolynomial.eval (equalityPoints shape points count widths point)
          (MvPolynomial.MLE (slice shape admitted tables bit lane)) = 0

private def sliceValues {Factor Term : Type} [Fintype Term] {n k : ℕ}
    (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : Factor → Bool → MatrixFold.Cube n → Fin k → Goldilocks) (bit : Bool) (lane : Fin k) :
    PackedZeroEquality.Cell n → Goldilocks :=
  fun cell => PackedSumcheckRound.expression arity coefficient indices
    (fun factor => tables factor bit ((PackedEqualityCube.bits n).symm cell) lane)

private theorem weighted_slice {Factor Term : Type} [Fintype Term] {n k : ℕ}
    (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : Factor → Bool → MatrixFold.Cube n → Fin k → Goldilocks) (bit : Bool) (lane : Fin k)
    (point : Fin n → Goldilocks) :
    (∑ suffix, PackedEqualityCube.weight point suffix * PackedSumcheckRound.expression arity coefficient indices
      (fun factor => tables factor bit suffix lane)) =
      MvPolynomial.eval point (MvPolynomial.MLE (sliceValues arity coefficient indices tables bit lane)) := by
  exact (PackedEqualityCube.weighted_sum point (fun suffix => PackedSumcheckRound.expression arity coefficient indices
    (fun factor => tables factor bit suffix lane))).trans
    (PackedZeroEquality.weighted_sum point (sliceValues arity coefficient indices tables bit lane))

private theorem miss_witness {Factor Term : Type} [Fintype Term] {n k : ℕ}
    (nodes : PackedSumcheckRound.Node k ↪ Goldilocks) (arity : Term → ℕ) (coefficient : Term → Goldilocks)
    (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : Factor → Bool → MatrixFold.Cube n → Fin k → Goldilocks) (points : Fin k → Fin n → Goldilocks)
    (falseRelation : ¬PackedZeroFirst.Vanishes arity coefficient indices tables)
    (boundary : PackedZeroFirst.Boundary nodes (PackedZeroFirst.polynomial nodes arity coefficient indices tables
      (fun point => PackedEqualityCube.weight (points point)))) :
    ∃ bit lane, (∃ cell, sliceValues arity coefficient indices tables bit lane cell ≠ 0) ∧
      MvPolynomial.MLE (sliceValues arity coefficient indices tables bit lane) ≠ 0 ∧
      (MvPolynomial.MLE (sliceValues arity coefficient indices tables bit lane)).totalDegree ≤ n ∧
      ∀ point, MvPolynomial.eval (points point) (MvPolynomial.MLE (sliceValues arity coefficient indices tables bit lane)) = 0 := by
  classical
  change ¬∀ bit suffix lane, PackedSumcheckRound.expression arity coefficient indices
    (fun factor => tables factor bit suffix lane) = 0 at falseRelation
  push Not at falseRelation
  obtain ⟨bit,suffix,lane,nonzero⟩ := falseRelation
  have cellNonzero : sliceValues arity coefficient indices tables bit lane (PackedEqualityCube.bits n suffix) ≠ 0 := by
    simpa only [sliceValues,Equiv.symm_apply_apply] using nonzero
  have polynomialNonzero : MvPolynomial.MLE (sliceValues arity coefficient indices tables bit lane) ≠ 0 := by
    intro zero
    exact cellNonzero ((MvPolynomial.MLE_eq_zero_iff _).mp zero _)
  refine ⟨bit,lane,⟨_,cellNonzero⟩,polynomialNonzero,PackedZeroEquality.mle_degree _,?_⟩
  intro point
  have checked := boundary point bit lane
  have zeroSum : (∑ suffix, PackedEqualityCube.weight (points point) suffix *
      PackedSumcheckRound.expression arity coefficient indices (fun factor => tables factor bit suffix lane)) = 0 := by
    simpa only [PackedZeroFirst.polynomial_node] using checked
  exact (weighted_slice arity coefficient indices tables bit lane (points point)).symm.trans zeroSum

theorem miss_of_points (shape : Shape) (admitted : Admitted shape) (points : List (List GoldWord))
    (count : points.length = shape.width.val) (widths : ∀ point ∈ points, point.length = shape.numVariables.val-1) :
    Miss shape admitted points count widths := by
  intro tables falseRelation boundary
  exact miss_witness (nodes shape admitted) (arity shape) (coefficient shape) (factorIndex shape admitted) tables
    (equalityPoints shape points count widths) falseRelation boundary

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : Admitted shape,
      ∃ draw points,
        ∃ facts : NativeGoldSingleEqualityData.Facts world parent shape (execute shape proof fuel (initial parent shape proof) world).1.inner draw points,
          Miss shape admitted points facts.count facts.widths := by
  obtain ⟨draw,points,facts⟩ := NativeGoldSingleEqualityData.initialized parent shape proof fuel world output finished
  obtain ⟨bound,info,begun,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world output finished
  have metadata := (NativeGoldSingleZeroWire.begin_spec parent bound shape proof info begun).1
  have admitted := (NativeGoldPackedPolynomialSchema.metadata_schema shape info metadata).1
  exact ⟨info,metadata,admitted,draw,points,facts,miss_of_points shape admitted points facts.count facts.widths⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection
