import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstCancellation
import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # A matrix-dependent cluster of repaired answers concentrates on one vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Correction.Affine.Rigidity.Public.Rows (Coords)


variable {I : Type} [Fintype I] (k : ℕ)
    (D : I → Columns k → Batch k) (f : Guess k)

/-- A cluster can depend arbitrarily on the challenge. Its mass after deleting
any single answer is at least s. The cluster is never given to the solver. -/
def spread (C : Columns k) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ U : Set (Solution k),
    (∀ x ∈ U, ∀ y ∈ U, Short k (x - y)) ∧
    ∀ u : Solution k, s ≤ 𝔼 i, if answerOn k (D i) f C ∈ U ∧
      answerOn k (D i) f C ≠ u then (1:ℝ) else 0

theorem spread_square (C : Columns k) (s : ℝ) (h : spread k D f C s) :
    s^2 ≤ 𝔼 i, 𝔼 j, if closePair k (D i) (D j) f C then (1:ℝ) else 0 := by
  obtain ⟨hs,U,hu,hm⟩ := h
  let a := fun i ↦ answerOn k (D i) f C
  have ha : s ≤ 𝔼 i, if a i ∈ U then (1:ℝ) else 0 := by
    refine (hm 0).trans (Finset.expect_le_expect fun i _ ↦ ?_)
    change (if a i ∈ U ∧ a i ≠ 0 then (1:ℝ) else 0) ≤ _
    split_ifs <;> first | norm_num; done | tauto
  rw [sq]
  refine (mul_le_mul_of_nonneg_left ha hs).trans ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  split
  next hi =>
    rw [mul_one]
    refine (hm (a i)).trans (Finset.expect_le_expect fun j _ ↦ ?_)
    split
    next hj =>
      have hc : closePair k (D i) (D j) f C :=
        ⟨Ne.symm hj.2,hu _ hi _ hj.1⟩
      rw [ite_eq_left hc]
    split <;> norm_num
  rw [mul_zero]
  exact Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num

theorem spread_bound (s : Columns k → ℝ) (h : ∀ C, spread k D f C (s C)) :
    (expectation ($ᵗ Columns k) s)^2 ≤ 𝔼 i, 𝔼 j, pairRate k (D i) (D j) f := by
  have hb := SearchFiber.cauchy ($ᵗ Columns k) s (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ h0 ↦ absurd h0 one_ne_zero)
  simp only [expectation_const,div_one,one_mul] at hb
  refine hb.trans ?_
  simp only [pairRate,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  conv_rhs =>
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]
  rw [Finset.expect_comm (f := fun j C ↦ 𝔼 i, if closePair k (D i) (D j) f C then (1:ℝ) else 0)]
  refine Finset.expect_le_expect fun C _ ↦ ?_
  rw [Finset.expect_comm]
  exact spread_square k D f C _ (h C)

theorem spread_negligible (hs : UniformSIS) (A B : Polynomial ℕ)
    {J : ℕ → Type} [∀ j, Fintype (J j)] [∀ j, Nonempty (J j)]
    (G : ∀ j, J j → Columns j → Batch j) (F : ∀ j, Guess j)
    (hd : ∀ j i, BatchSize (matrixWires j) (width j) (G j i) (A.eval j))
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (s : ∀ j, Columns j → ℝ) (h : ∀ j C, spread j (G j) (F j) C (s j C)) :
    negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ Columns j) (s j))) := by
  choose p _ hp using fun j ↦ Finset.exists_max_image Finset.univ
    (fun z : J j × J j ↦ pairRate j (G j z.1) (G j z.2) (F j)) Finset.univ_nonempty
  refine SearchFiber.decay_of_square _ ?_ (negligible_of_le ?_
    (pair_negligible hs A B _ _ F (fun j ↦ hd j (p j).1) (fun j ↦ hd j (p j).2) hf))
  · intro j
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact Finset.expect_nonneg fun C _ ↦ (h j C).1
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (spread_bound j _ _ _ (h j)).trans ?_
  refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
  exact Finset.expect_le Finset.univ_nonempty fun l _ ↦ hp j (i,l) (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
