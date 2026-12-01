module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal
@[expose] public section

/-! Actual raw terminal acceptance implies the existing finite polynomial
terminal check at precisely the received factor/equality/expected getters.
All dimensions, coefficients and factor indices are derived from the
native check; no independent polynomial or expression is an input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Row)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex factorWord expression)

def fieldVector (width : ℕ) (words : List GoldWord) (size : words.length = width) : Fin width → Goldilocks :=
  fun lane => goldValue (words[lane.val]'(by rw [size]; exact lane.isLt))

theorem accepted_check (shape : Shape) (claim : Subclaim) (factors : List Row)
    (checked : NativeGoldPackedTerminal.check shape claim factors = true) :
    ∃ (admitted : Admitted shape) (count : factors.length = shape.numFactors.val)
      (widths : ∀ row ∈ factors, row.val.length = shape.width.val)
      (equalitySize : claim.equality.length = shape.width.val) (expectedSize : claim.expected.length = shape.width.val),
      PackedZeroTerminal.check (arity shape) (coefficient shape) (factorIndex shape admitted)
        (fun factor lane => goldValue (factorWord shape factors count widths factor lane))
        (fieldVector shape.width.val claim.equality equalitySize) (fieldVector shape.width.val claim.expected expectedSize) = true := by
  obtain ⟨actual,computed,admitted,count,widths,size,expectedCount,equalityCount,related⟩ := NativeGoldPackedTerminal.accepted shape claim factors checked
  obtain ⟨actualSize,meaning⟩ := NativeGoldPackedExpressionMeaning.evaluate_field shape admitted factors count widths actual computed
  have equalitySize := equalityCount.symm.trans size
  have expectedSize := expectedCount.symm.trans size
  refine ⟨admitted,count,widths,equalitySize,expectedSize,PackedZeroTerminal.check_iff _ _ _ _ _ _ |>.mpr ?_⟩
  intro lane
  have actualBound : lane.val < actual.length := by rw [actualSize]; exact lane.isLt
  have equalityBound : lane.val < claim.equality.length := by rw [equalitySize]; exact lane.isLt
  have expectedBound : lane.val < claim.expected.length := by rw [expectedSize]; exact lane.isLt
  have zipped : lane.val < (actual.zip claim.equality).length := by simp only [List.length_zip]; omega
  have individual := (List.forall₂_iff_get.mp related).2 lane.val zipped expectedBound
  simp only [List.get_eq_getElem,List.getElem_zip] at individual
  change expression shape admitted factors count widths lane * goldValue claim.equality[lane.val] = goldValue claim.expected[lane.val]
  rw [←meaning lane]
  exact individual

theorem accepted_reduced (shape : Shape) (claim : Subclaim) (factors : List Row)
    (checked : NativeGoldPackedTerminal.check shape claim factors = true) :
    ∃ (admitted : Admitted shape) (count : factors.length = shape.numFactors.val)
      (widths : ∀ row ∈ factors, row.val.length = shape.width.val)
      (equalitySize : claim.equality.length = shape.width.val) (expectedSize : claim.expected.length = shape.width.val),
      (fun lane => PackedSumcheckRound.expression (fun term => arity shape term+1) (coefficient shape)
        (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
        (Sum.elim (fun factor => goldValue (factorWord shape factors count widths factor lane))
          (fun _ => fieldVector shape.width.val claim.equality equalitySize lane))) =
      fieldVector shape.width.val claim.expected expectedSize := by
  obtain ⟨admitted,count,widths,equalitySize,expectedSize,accepted⟩ := accepted_check shape claim factors checked
  have native := (PackedZeroTerminal.check_iff _ _ _ _ _ _).mp accepted
  refine ⟨admitted,count,widths,equalitySize,expectedSize,?_⟩
  funext lane
  rw [PackedZeroFirst.reduced_expression,mul_comm]
  exact native lane

end FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning
