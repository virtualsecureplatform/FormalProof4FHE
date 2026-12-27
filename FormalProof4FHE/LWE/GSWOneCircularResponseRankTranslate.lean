import FormalProof4FHE.LWE.GSWOneCircularResponseEnergyOrigin

/-! # A pointwise estimate from the rank of real translates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open ResponseEnergy (signal rate average baseline point bias energy origin)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable {G : Type} [Fintype G] [AddCommGroup G]

noncomputable def translates (f : G → ℝ) : Matrix G G ℝ := Matrix.of fun x y ↦ f (y-x)

theorem value (f : G → ℝ) :
    (f 0)^2 ≤ ((translates f).rank:ℝ) * 𝔼 x, (f x)^2 := by
  have hr (x : G) : (∑ y, translates f x y ^ 2) ≤ ∑ z, (f z)^2 := by
    exact le_of_eq (Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ rfl)
  have hh := OrdinaryRank.diagonal (translates f) hr
  simp only [translates,of_apply,sub_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (f 0 ^ 2)]
  exact hh

theorem lift_rank [SampleableType G] (f : G → ℝ) (W : G → ProbComp G) (g : G → ℝ)
    (h : ∀ i j, g (j-i) = expectation (W j) (translates f i) - expectation ($ᵗ G) (translates f i)) :
    (translates g).rank ≤ (translates f).rank := by
  let J := Matrix.of fun x y ↦ Pr[= x | W y].toReal - Pr[= x | $ᵗ G].toReal
  have he : translates g = translates f * J := by
    ext i j
    change g (j-i) = _
    rw [h]
    unfold expectation
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [J,of_apply]
    ring
  rw [he]
  exact Matrix.rank_mul_le_left _ _

theorem mean {I : Type} [Fintype I] (f : I → G → ℝ) (c : I → ℕ)
    (hc : ∀ i, (translates (f i)).rank ≤ c i) :
    |𝔼 i, f i 0|^2 ≤ (𝔼 i, (c i:ℝ)) * 𝔼 i, 𝔼 w, (f i w)^2 := by
  let a (i : I) := (c i:ℝ)
  let b (i : I) := 𝔼 w, (f i w)^2
  have ha (i) : 0 ≤ a i := Nat.cast_nonneg _
  have hb (i) : 0 ≤ b i := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hv (i) : |f i 0| ≤ Real.sqrt (a i) * Real.sqrt (b i) := by
    rw [← Real.sqrt_mul (ha i),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((value (f i)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i)) (hb i)))
  have hh := (Finset.abs_expect_le Finset.univ (fun i ↦ f i 0)).trans
    (Finset.expect_le_expect fun i _ ↦ hv i)
  refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
    ((Finset.expect_mul_sq_le_sq_mul_sq _ (fun i ↦ Real.sqrt (a i))
      (fun i ↦ Real.sqrt (b i))).trans ?_)
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)]
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseRank
