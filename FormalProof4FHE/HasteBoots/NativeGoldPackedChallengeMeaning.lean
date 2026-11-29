module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair
@[expose] public section

/-! Interpret the actual raw native challenge matrices as the packed
sumcheck matrix pair. Original scan outputs, even/odd node addresses and
row-major payload getters determine every semantic matrix entry. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedChallengePair (challengePair coefficients)
open scoped BigOperators
noncomputable section

def nodeEquiv (width : ℕ) : PackedSumcheckRound.Node width ≃ Fin (2*width) :=
  Equiv.ofBijective NativePackedInterpolation.nodeIndex
    ⟨NativePackedInterpolation.nodeIndex_injective,NativePackedZeroFirst.nodeIndex_surjective⟩

private theorem basis_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (equiv : I ≃ J) (nodes : J → Goldilocks) (index : I) :
    Lagrange.basis Finset.univ (fun i => nodes (equiv i)) index = Lagrange.basis Finset.univ nodes (equiv index) := by
  classical
  unfold Lagrange.basis
  refine Finset.prod_bij (fun other _ => equiv other) ?_ ?_ ?_ ?_
  · intro other member
    exact Finset.mem_erase.mpr ⟨fun same => (Finset.mem_erase.mp member).1 (equiv.injective same),Finset.mem_univ _⟩
  · intro first _ second _ same
    exact equiv.injective same
  · intro other member
    refine ⟨equiv.symm other,?_,equiv.apply_symm_apply other⟩
    exact Finset.mem_erase.mpr ⟨fun same => (Finset.mem_erase.mp member).1
      (by rw [←equiv.apply_symm_apply other,same]),Finset.mem_univ _⟩
  · intro other _
    rfl

theorem coefficients_eq (width : ℕ) (small : 2*width ≤ goldilocksModulus) (point : GoldWord) (bit : Bool) (lane : Fin width) :
    coefficients width small point bit lane =
      (Lagrange.basis Finset.univ (NativePackedInterpolation.nodes goldilocksModulus small) (bit,lane)).eval (goldValue point) := by
  have reindexed := basis_reindex (nodeEquiv width)
    (NativePackedInterpolation.consecutive (F := Goldilocks) goldilocksModulus small) (bit,lane)
  exact congrArg (fun poly : Polynomial Goldilocks => poly.eval (goldValue point)) reindexed.symm

/-- Actual flattened raw words determine each original semantic matrix
entry. The getter's successful domain follows from the payload identity. -/
theorem matrix_value (width : ℕ) (matrix : NativeGoldMatrix.Matrix)
    (entries : Fin width → Fin width → Goldilocks)
    (encoded : matrix.values.map goldValue = (List.ofFn (fun row => List.ofFn (entries row))).flatten) :
    NativeGoldMatrixWeights.value width matrix = entries := by
  funext row column
  have bound := NativeGoldMatrixMeaning.address_bound width row column
  have address : (⟨row.val*width+column.val,bound⟩ : Fin (width*width)) = finProdFinEquiv (row,column) := by
    apply Fin.ext
    change row.val*width+column.val = column.val+width*row.val
    ac_rfl
  have atIndex := congrArg (fun values : List Goldilocks => values[row.val*width+column.val]?) encoded
  rw [NativeGoldPackedMeaning.flatten_ofFn] at atIndex
  simp only [List.getElem?_map,List.getElem?_ofFn,dite_eq_left bound,address,Equiv.symm_apply_apply] at atIndex
  obtain ⟨word,found,correct⟩ := Option.map_eq_some_iff.mp atIndex
  simp only [NativeGoldMatrixWeights.value,found,Option.getD_some]
  exact correct

/-- The returned native matrices have exactly the challenge-pair semantics
used by packed sumcheck and ZeroCheck. No incoming matrix equality is used. -/
theorem semantic (width : ℕ) (challenges : Fin width → GoldWord)
    (positive : width ≠ 0) (squareFits : width*width < 2^64) (small : 2*width ≤ goldilocksModulus)
    (pair : Pair) (computed : challengePair (List.ofFn challenges) = some pair) :
    NativeGoldPackedMeaning.pairValue width pair =
      PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small)
        (fun lane => goldValue (challenges lane)) := by
  obtain ⟨actual,built,_,_,zero,one⟩ := NativeGoldPackedChallengePair.challenge_complete width challenges positive squareFits small
  have same := Option.some.inj (built.symm.trans computed)
  subst pair
  have zeroValue := matrix_value width actual.zero _ zero
  have oneValue := matrix_value width actual.one _ one
  funext bit row column
  cases bit <;> simp only [NativeGoldPackedMeaning.pairValue,Bool.false_eq_true,ite_false,ite_true]
  · rw [zeroValue]
    exact coefficients_eq width small (challenges row) false column
  · rw [oneValue]
    exact coefficients_eq width small (challenges row) true column

theorem checked_pair (width : ℕ) (challenges : Fin width → GoldWord)
    (positive : width ≠ 0) (squareFits : width*width < 2^64) (small : 2*width ≤ goldilocksModulus) :
    ∃ pair, challengePair (List.ofFn challenges) = some pair ∧
      NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true ∧
      NativeGoldPackedMeaning.pairValue width pair =
        PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small)
          (fun lane => goldValue (challenges lane)) := by
  obtain ⟨pair,computed,zero,one,_,_⟩ := NativeGoldPackedChallengePair.challenge_complete width challenges positive squareFits small
  exact ⟨pair,computed,zero,one,semantic width challenges positive squareFits small pair computed⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
