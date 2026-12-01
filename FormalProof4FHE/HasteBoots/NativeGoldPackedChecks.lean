module
public import FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire
public import FormalProof4FHE.HasteBoots.NativePackedZeroFirst
@[expose] public section

/-! Literal raw packed ZeroCheck checks and their polynomial contract.
Missing unchecked native accesses are explicit failures. Accepted original
metadata supplies all interpolation and adjacent-lane bounds; no received
polynomial or degree certificate is a verifier input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedChecks
open NativeGoldPackedShape (Shape validate roundDegree)
open NativeGoldPackedZeroWire (Row First)
open NativeFieldRepresentation (GoldWord goldValue goldCanonical)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldBaseInterpolation (polynomial)

def boundary (width : ℕ) (row : Row) : Bool :=
  (List.range (2*width)).all (fun index => match row.val[index]? with
    | none => false
    | some value => decide (goldCanonical value = 0))

/-- The native first shape and zero-boundary guards, using the degree
computed from this original statement's complete term list. -/
def checkFirst (shape : Shape) (first : First) : Bool :=
  match validate shape with
  | none => false
  | some degree => decide (first.val.length = shape.width.val) &&
      first.val.all (fun row => decide (row.val.length = degree+1) && boundary shape.width.val row)

def adjacent (row expected : Row) (lane : ℕ) : Bool :=
  match row.val[2*lane]?,row.val[2*lane+1]?,expected.val[lane]? with
  | some first,some second,some claim =>
      decide (goldCanonical (NativeGoldArithmetic.add first second) = goldCanonical claim)
  | _,_,_ => false

def checkRound (width : ℕ) (row expected : Row) : Bool :=
  (List.range width).all (adjacent row expected)

theorem boundary_iff (width : ℕ) (row : Row) (fits : 2*width ≤ row.val.length) :
    boundary width row = true ↔ ∀ index : Fin (2*width),
      goldValue (row.val[index.val]'(index.isLt.trans_le fits)) = 0 := by
  simp only [boundary,List.all_eq_true,List.mem_range]
  constructor
  · intro checked index
    have actual := checked index.val index.isLt
    simpa only [List.getElem?_eq_getElem (index.isLt.trans_le fits),decide_eq_true_eq,
      NativeGoldInverse.canonical_zero_iff] using actual
  · intro checked index inside
    simpa only [List.getElem?_eq_getElem (inside.trans_le fits),decide_eq_true_eq,
      NativeGoldInverse.canonical_zero_iff] using checked ⟨index,inside⟩

/-- Each equation retains its original adjacent checks. There is no sum or
random combination of independently claimed equations. -/
theorem checkRound_iff (width : ℕ) (row expected : Row)
    (rowFits : 2*width ≤ row.val.length) (expectedFits : width ≤ expected.val.length) :
    checkRound width row expected = true ↔ ∀ lane : Fin width,
      goldValue (row.val[2*lane.val]'(by have := lane.isLt; omega)) +
        goldValue (row.val[2*lane.val+1]'(by have := lane.isLt; omega)) =
      goldValue (expected.val[lane.val]'(lane.isLt.trans_le expectedFits)) := by
  have atLane (lane : ℕ) (inside : lane < width) : adjacent row expected lane = true ↔
      goldValue (row.val[2*lane]'(by omega)) + goldValue (row.val[2*lane+1]'(by omega)) =
        goldValue (expected.val[lane]'(inside.trans_le expectedFits)) := by
    simp only [adjacent,List.getElem?_eq_getElem (by omega : 2*lane < row.val.length),
      List.getElem?_eq_getElem (by omega : 2*lane+1 < row.val.length),
      List.getElem?_eq_getElem (inside.trans_le expectedFits),decide_eq_true_eq,
      ←NativeFieldRepresentation.goldValue_eq_iff,NativeGoldArithmetic.add_value]
  simp only [checkRound,List.all_eq_true,List.mem_range]
  constructor
  · intro checked lane; exact (atLane lane.val lane.isLt).mp (checked lane.val lane.isLt)
  · intro checked lane inside; exact (atLane lane inside).mpr (checked ⟨lane,inside⟩)

theorem first_checked (shape : Shape) (first : First) (checked : checkFirst shape first = true) :
    ∃ degree, validate shape = some degree ∧ first.val.length = shape.width.val ∧
      ∀ row ∈ first.val, row.val.length = degree+1 ∧ boundary shape.width.val row = true := by
  cases accepted : validate shape with
  | none => simp only [checkFirst,accepted,Bool.false_eq_true] at checked
  | some degree =>
      simp only [checkFirst,accepted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
      exact ⟨degree,rfl,checked.1,checked.2⟩

noncomputable section

/-- The actual raw adjacent checks are precisely the packed polynomial
recurrences. Width, node injectivity and degree come from native validation. -/
theorem round_polynomial (shape : Shape) (degree : ℕ) (accepted : validate shape = some degree)
    (row expected : Row) (width : row.val.length = degree+1) (expectedWidth : expected.val.length = shape.width.val) :
    checkRound shape.width.val row expected = true ↔
      PackedSumcheckProbability.Checks
        (NativePackedInterpolation.nodes goldilocksModulus
          ((NativeGoldPackedShape.interpolation_capacity shape degree accepted).trans
            (NativeGoldPackedShape.validated_degree shape degree accepted).2.1.le))
        (fun lane => goldValue (expected.val[lane.val]'(by rw [expectedWidth]; exact lane.isLt)))
        (polynomial degree row.val width) := by
  have capacity := NativeGoldPackedShape.interpolation_capacity shape degree accepted
  have small := (NativeGoldPackedShape.validated_degree shape degree accepted).2.1.le
  let values : Fin (degree+1) → Goldilocks := fun node => goldValue (row.val[node.val]'(by rw [width]; exact node.isLt))
  have poly : polynomial degree row.val width =
      NativePackedInterpolation.messagePolynomial (NativePackedInterpolation.consecutive goldilocksModulus small) values := by
    simp only [NativeGoldBaseInterpolation.polynomial,NativeInterpolationPolynomial.polynomial,
      NativePackedInterpolation.messagePolynomial,NativePackedInterpolation.consecutive,List.getElem_map,values]
    rfl
  rw [poly,←NativePackedInterpolation.checks_iff goldilocksModulus small capacity]
  exact checkRound_iff shape.width.val row expected (by omega) expectedWidth.ge

/-- A checked first message supplies all original polynomials and their
special zero boundary internally, including every point and packing lane. -/
theorem first_contract (shape : Shape) (first : First) (checked : checkFirst shape first = true) :
    ∃ degree, ∃ accepted : validate shape = some degree,
      ∃ count : first.val.length = shape.width.val,
      ∃ widths : ∀ row ∈ first.val, row.val.length = degree+1,
      let polynomials := fun point : Fin shape.width.val => polynomial degree
        (first.val[point.val]'(by rw [count]; exact point.isLt)).val
        (widths _ (List.getElem_mem (by rw [count]; exact point.isLt)))
      (∀ point, (polynomials point).natDegree ≤ degree) ∧
        PackedZeroFirst.Boundary
          (NativePackedInterpolation.nodes goldilocksModulus
            ((NativeGoldPackedShape.interpolation_capacity shape degree accepted).trans
              (NativeGoldPackedShape.validated_degree shape degree accepted).2.1.le)) polynomials := by
  obtain ⟨degree,accepted,count,rows⟩ := first_checked shape first checked
  let widths : ∀ row ∈ first.val, row.val.length = degree+1 := fun row member => (rows row member).1
  refine ⟨degree,accepted,count,widths,?_,?_⟩
  · intro point
    exact NativeGoldBaseInterpolation.polynomial_degree _ _ _
      (by have small := (NativeGoldPackedShape.validated_degree shape degree accepted).2.1; omega)
  · intro point bit lane
    have member := List.getElem_mem (by rw [count]; exact point.isLt)
    have size := widths _ member
    have capacity := NativeGoldPackedShape.interpolation_capacity shape degree accepted
    have zero := (boundary_iff shape.width.val _ (by omega)).mp (rows _ member).2
      (NativePackedInterpolation.nodeIndex (bit,lane))
    have node := NativeGoldBaseInterpolation.polynomial_node degree _ size
      (by have small := (NativeGoldPackedShape.validated_degree shape degree accepted).2.1; omega)
      (Fin.castLE capacity (NativePackedInterpolation.nodeIndex (bit,lane)))
    exact node.trans zero

end
end FormalProof4FHE.HasteBoots.NativeGoldPackedChecks
