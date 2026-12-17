import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSecondExtraction

/-! # Short vectors with small syndromes distinguish binary LWE -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords rows index)
open TFHE.NoiseBounds LatticeCrypto
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

namespace Approx
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag countCols order reorder MatrixIn Row problem close half)

def slack (k : ℕ) := modulus k / (32 * depth k)

def tolerance (k : ℕ) := wideRadius k + slack k

def threshold (k : ℕ) := 2 * Dual.limit k + depth k * slack k

def near (k : ℕ) (W : Columns k) (u : Solution k) :=
  u ≠ 0 ∧ Short k u ∧ ∀ i, mag ((asMatrix k W *ᵥ u) i) ≤ tolerance k

theorem of_solves (k : ℕ) (W : Columns k) (u : Solution k) (h : Solves k W u) :
    near k W u := by
  refine ⟨h.1,h.2.1,fun i ↦ ?_⟩
  rw [h.2.2,Pi.zero_apply]
  simpa [mag] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
    (Nat.zero_le (tolerance k))

theorem cancel (k : ℕ) (A : MatrixIn k) (u : Solution k)
    (hu : near k (reorder k A) u) (s : Fin (depth k) → Bool)
    (e : Row k) (he : ∀ j, mag (e j) ≤ narrowPrecision k) :
    mag ((vecMul (binaryEmbed s) A + e) ⬝ᵥ (u ∘ order k)) ≤ threshold k := by
  have hz : A *ᵥ (u ∘ order k) = asMatrix k (reorder k A) *ᵥ u := by
    funext j
    change (∑ i, A j i * u (order k i)) = ∑ c, A j ((order k).symm c) * u c
    exact Fintype.sum_equiv (order k) (fun i ↦ A j i * u (order k i))
      (fun c ↦ A j ((order k).symm c) * u c) (by intro i; simp)
  rw [add_dotProduct,← dotProduct_mulVec,hz,threshold,two_mul,add_right_comm]
  unfold mag
  refine (centeredRepr_add_natAbs_le (q := modulus k) _ _).trans (Nat.add_le_add ?_ ?_)
  · have hb (i : Fin (depth k)) :
        mag (binaryEmbed s i * ((asMatrix k (reorder k A) *ᵥ u) i)) ≤ tolerance k := by
      cases hs : s i
      · simp only [binaryEmbed,hs,Bool.false_eq_true,ite_false,zero_mul]
        simpa [mag] using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
          (Nat.zero_le (tolerance k))
      simpa [binaryEmbed,hs] using hu.2.2 i
    refine (centeredRepr_finset_sum_natAbs_le _ _).trans
      ((Finset.sum_le_sum (fun i _ ↦ hb i)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,tolerance,Nat.mul_add,Dual.limit]
    have hd : depth k ≤ countCols k := by
      simp only [countCols,Coords,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
      have := depth_le k
      omega
    refine Nat.add_le_add_right ?_ _
    exact Nat.mul_le_mul hd (Nat.le_mul_of_pos_left _ (by unfold narrowPrecision scale; positivity))
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ (centeredRepr_mul_natAbs_le _ _).trans
    (Nat.mul_le_mul (he i) (hu.2.1 (order k i))))).trans ?_
  simp [Dual.limit]

theorem margin : ∀ᶠ j in Filter.atTop, 32 * Dual.limit j < modulus j := by
  let D : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  filter_upwards [eventually_polynomial_lt (32 * ((1 + (D + (D + D + Polynomial.X + 1))) *
    (Polynomial.X+1)^4)), Filter.eventually_ge_atTop 1] with j h hj
  simp only [D,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_pow] at h
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hc : countCols j = 1+(dimension j+rows j) := by
    simp only [countCols,Coords,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  have hr : rows j ≤ dimension j + dimension j + j + 1 :=
    Nat.succ_le_succ (Nat.div_le_self _ _)
  rw [← radius_eq j hj,Dual.limit,← Nat.mul_assoc (countCols j),← Nat.mul_assoc,hc]
  apply Nat.mul_lt_mul_of_pos_right _ (by unfold wideRadius GSWOneCircular.weight radius; positivity)
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0<2)
    (show j ≤ scale j by unfold scale; omega))
  refine lt_of_le_of_lt ?_ h
  rw [hn] at hr ⊢
  unfold narrowPrecision scale at *
  gcongr


theorem room : ∀ᶠ j in Filter.atTop, 8 * threshold j < modulus j := by
  filter_upwards [margin] with j hj
  have h : 32 * (depth j * slack j) ≤ modulus j := by
    rw [← Nat.mul_assoc,slack]
    exact Nat.mul_div_le _ _
  unfold threshold
  omega

end Approx

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
