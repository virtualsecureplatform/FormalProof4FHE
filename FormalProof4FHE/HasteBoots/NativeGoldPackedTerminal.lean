module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedExpression
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor
@[expose] public section

/-! Boolean erasure of native `ZeroSubclaim::check`. Every original lane is
checked separately after evaluating the original raw sum of products. This
guard does not authenticate the supplied factor vectors; the enclosing
native caller must push those same vectors and query to the PCS registry. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Row)
open NativeFieldRepresentation (GoldWord goldValue goldCanonical)

def identity (actual equality expected : List GoldWord) : Bool :=
  decide (actual.length = expected.length) && decide (actual.length = equality.length) &&
    ((actual.zip equality).zip expected).all (fun entry =>
      decide (goldCanonical (NativeGoldArithmetic.mul entry.1.1 entry.1.2) = goldCanonical entry.2))

def check (shape : Shape) (claim : Subclaim) (factors : List Row) : Bool :=
  match NativeGoldPackedExpression.evaluate shape factors with
  | none => false
  | some actual => identity actual claim.equality claim.expected

theorem identity_iff (actual equality expected : List GoldWord) : identity actual equality expected = true ↔
    actual.length = expected.length ∧ actual.length = equality.length ∧
      List.Forall₂ (fun pair value => goldValue pair.1*goldValue pair.2 = goldValue value) (actual.zip equality) expected := by
  simp only [identity,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨expectedCount,equalityCount⟩,checked⟩
    refine ⟨expectedCount,equalityCount,List.forall₂_iff_zip.mpr ⟨?_,?_⟩⟩
    · simp only [List.length_zip,←equalityCount,Nat.min_self,expectedCount]
    · intro pair value member
      have matched := checked (pair,value) member
      rw [←NativeFieldRepresentation.goldValue_eq_iff,NativeGoldArithmetic.mul_value] at matched
      exact matched
  · rintro ⟨expectedCount,equalityCount,related⟩
    refine ⟨⟨expectedCount,equalityCount⟩,?_⟩
    intro entry member
    have matched := List.forall₂_zip related member
    rw [←NativeFieldRepresentation.goldValue_eq_iff,NativeGoldArithmetic.mul_value]
    exact matched

theorem accepted (shape : Shape) (claim : Subclaim) (factors : List Row) (checked : check shape claim factors = true) :
    ∃ actual, NativeGoldPackedExpression.evaluate shape factors = some actual ∧
      NativeGoldPackedShape.Admitted shape ∧ factors.length = shape.numFactors.val ∧
      (∀ factor ∈ factors, factor.val.length = shape.width.val) ∧ actual.length = shape.width.val ∧
      actual.length = claim.expected.length ∧ actual.length = claim.equality.length ∧
      List.Forall₂ (fun pair value => goldValue pair.1*goldValue pair.2 = goldValue value)
        (actual.zip claim.equality) claim.expected := by
  cases computed : NativeGoldPackedExpression.evaluate shape factors with
  | none => simp only [check,computed,Bool.false_eq_true] at checked
  | some actual =>
      simp only [check,computed] at checked
      have identity := (identity_iff actual claim.equality claim.expected).mp checked
      have domain := NativeGoldPackedExpression.evaluate_spec shape factors actual computed
      exact ⟨actual,rfl,domain.1,domain.2.1,domain.2.2.1,domain.2.2.2.1,identity⟩

theorem lane_checked (shape : Shape) (claim : Subclaim) (factors : List Row) (checked : check shape claim factors = true) :
    ∃ actual, NativeGoldPackedExpression.evaluate shape factors = some actual ∧
      ∃ (actualSize : actual.length = shape.width.val) (equalitySize : claim.equality.length = shape.width.val)
        (expectedSize : claim.expected.length = shape.width.val),
        ∀ lane : Fin shape.width.val,
          goldValue (actual[lane.val]'(by rw [actualSize]; exact lane.isLt)) *
            goldValue (claim.equality[lane.val]'(by rw [equalitySize]; exact lane.isLt)) =
          goldValue (claim.expected[lane.val]'(by rw [expectedSize]; exact lane.isLt)) := by
  obtain ⟨actual,computed,_,_,_,size,expectedSize,equalitySize,related⟩ := accepted shape claim factors checked
  refine ⟨actual,computed,size,equalitySize.symm.trans size,expectedSize.symm.trans size,?_⟩
  intro lane
  have actualBound : lane.val < actual.length := by rw [size]; exact lane.isLt
  have equalityBound : lane.val < claim.equality.length := by rw [←equalitySize]; exact actualBound
  have expectedBound : lane.val < claim.expected.length := by rw [←expectedSize]; exact actualBound
  have zipped : lane.val < (actual.zip claim.equality).length := by simp only [List.length_zip]; omega
  have individual := (List.forall₂_iff_get.mp related).2 lane.val zipped expectedBound
  simpa only [List.get_eq_getElem,List.getElem_zip] using individual

end FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal
