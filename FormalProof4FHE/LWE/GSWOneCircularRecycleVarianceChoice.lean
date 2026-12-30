import FormalProof4FHE.LWE.GSWOneCircularRecycleVarianceBound

/-! # An adaptive choice from many uniform tables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RecycleVariance
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

section
variable {A J : Type} [Fintype A] [Nonempty A] [Fintype J] {m n r w : ℕ}

theorem choose (g : J → A → ℝ) (which : A → J) {c : ℝ}
    (h : ∀ j, 4 * (𝔼 x, (g j x)^2) ≤ c) :
    4 * (𝔼 x, g (which x) x)^2 ≤ Fintype.card J * c := by
  have hi (x : A) : (g (which x) x)^2 ≤ ∑ j, (g j x)^2 :=
    Finset.single_le_sum (f := fun j ↦ (g j x)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (which x))
  refine (mul_le_mul_of_nonneg_left
    ((Tangent.mean_square _).trans (Finset.expect_le_expect fun x _ ↦ hi x))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

theorem rate (g : J → A → ℝ) (which : A → J)
    (h : ∀ j, 4 * (𝔼 x, (g j x)^2) ≤ (m:ℝ)^2 * (n / (2:ℝ)^r))
    (hb : Fintype.card J * n * 2^(2*w) ≤ 2^r) :
    𝔼 x, g (which x) x ≤ (m:ℝ) * (1/2:ℝ)^w := by
  have he := choose g which h
  have hh : (Fintype.card J:ℝ) * n / 2^r ≤ ((1/2:ℝ)^w)^2 := by
    rw [← pow_mul,mul_comm w,one_div,inv_pow,← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hb
  have hc := mul_le_mul_of_nonneg_left hh (sq_nonneg (m:ℝ))
  have hp : 0 ≤ (m:ℝ) * (1/2:ℝ)^w := by positivity
  apply le_of_sq_le_sq _ hp
  rw [mul_pow]
  refine le_trans ?_ hc
  rw [mul_div_assoc,mul_left_comm]
  exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4)) he

theorem moved (f : A → ℝ) (e : J → Equiv.Perm A) (which : A → J)
    (h : 4 * (𝔼 x, (f x)^2) ≤ (m:ℝ)^2 * (n / (2:ℝ)^r))
    (hb : Fintype.card J * n * 2^(2*w) ≤ 2^r) :
    𝔼 x, f (e (which x) x) ≤ (m:ℝ) * (1/2:ℝ)^w := by
  refine rate (fun j x ↦ f (e j x)) which (fun j ↦ ?_) hb
  exact (congrArg (fun y : ℝ ↦ 4*y)
    (Fintype.expect_equiv (e j) _ (fun x ↦ (f x)^2) fun _ ↦ rfl)).le.trans h

end

end FormalProof4FHE.LWE.GSWOneCircular.RecycleVariance
