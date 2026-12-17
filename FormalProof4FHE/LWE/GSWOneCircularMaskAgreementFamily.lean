import FormalProof4FHE.LWE.GSWOneCircularMaskAgreementGSW

/-! # Even a secret-dependent choice from a polynomial list rarely gives exact phases -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Agreement
open Restriction Prediction GSWSampling Tangent.Clique Classical

variable {q d n N : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Model g p d n)

noncomputable def equalPhase (s : Bits n) : ℝ :=
  if phase g p E s = Direct.signal g p s ∅ then 1 else 0

theorem rate (hq : 1 < q) (hg : 0 < g.levels) :
    (𝔼 s, equalPhase g p E s) ≤ ((d:ℝ)+1) / 2^d := by
  rw [← Fintype.expect_equiv (join E.layout Bool)
    (fun y ↦ equalPhase g p E (join E.layout Bool y)) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  have he (a : Bits d) : equalPhase g p E (join E.layout Bool (a,b)) =
      if agrees g p E b a then (1:ℝ) else 0 := by
    unfold equalPhase agrees
    split <;> simp_all
  simp only [he, Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hits_le g p E b hq hg

variable (C : Fin N → Model g p d n) (i : Bits n → Fin N)

theorem selection (hq : 1 < q) (hg : 0 < g.levels) :
    (𝔼 s, equalPhase g p (C (i s)) s) ≤ N * (((d:ℝ)+1) / 2^d) := by
  have hs (s : Bits n) : equalPhase g p (C (i s)) s ≤ ∑ j, equalPhase g p (C j) s :=
    Finset.single_le_sum (f := fun j ↦ equalPhase g p (C j) s)
      (fun _ _ ↦ by unfold equalPhase; split <;> norm_num) (Finset.mem_univ _)
  refine (Finset.expect_le_expect fun s _ ↦ hs s).trans ?_
  rw [Finset.expect_sum_comm]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ rate g p (C j) hq hg)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem negligible_selection {r m : ℕ → ℕ}
    (F : ∀ k, Fin (m k) → Model (native k) (publicSamples k) (r k) (dimension k))
    (I : ∀ k, Bits (dimension k) → Fin (m k))
    (P : Polynomial ℕ) (hp : ∀ᶠ k in Filter.atTop, m k ≤ P.eval k)
    (hr : ∀ᶠ k in Filter.atTop, k ≤ r k) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 s, equalPhase (native k) (publicSamples k)
      (F k (I k s)) s)) := by
  let Q : Polynomial ℕ := 2 * (Polynomial.X + 1)^5 + 1
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (P * Q))
  filter_upwards [hp, hr] with k hk hd
  have he : Q.eval k = dimension k + 1 := by
    simp [Q, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hn : r k ≤ dimension k := by
    have h := Fintype.card_congr (F k (I k (fun _ ↦ false))).layout
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  rw [Polynomial.eval_mul, he, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have hq : 1 < modulus k := by
    unfold modulus
    exact one_lt_pow₀ (by norm_num) (by simp [scale])
  refine (selection (native k) (publicSamples k) (F k) (I k) hq (Orbit.levels k)).trans ?_
  rw [div_eq_mul_inv, show ((2:ℝ)^r k)⁻¹ = (1/2 : ℝ)^r k by simp]
  refine mul_le_mul (Nat.cast_le.mpr hk) ?_ (by positivity) (by positivity)
  refine mul_le_mul (add_le_add_left (Nat.cast_le.mpr hn) _) ?_ (by positivity) (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Agreement
