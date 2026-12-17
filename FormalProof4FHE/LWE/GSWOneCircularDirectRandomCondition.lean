import FormalProof4FHE.LWE.GSWOneCircularDirectRandomDensity

/-! # Controlling the average of squared conditional means -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate BinaryGuessCheck

variable {n d m b : ℕ} (h : d ≤ n) (s : Bits n)
local notation "L" => layer d m

noncomputable def mixDensity (m : ℕ) (g : Groups d → ℝ) (r : Tape n) :=
  𝔼 S ∈ layer d m, g S * density h s S r

theorem mix_bound (hd : m ≤ d) (hm : m^2 ≤ d*b) (g : Groups d → ℝ) :
    (𝔼 r, (mixDensity h s m g r)^2) ≤ ((4:ℝ)^b) * 𝔼 S ∈ L, (g S)^2 := by
  refine le_trans (le_of_eq ?_) (quadratic hd hm g)
  unfold mixDensity
  simp_rw [pow_two, Finset.expect_mul]
  conv_lhs => arg 2; ext r; arg 2; ext S; rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun S _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  simp_rw [mul_mul_mul_comm (g S) _ (g T), ← Finset.mul_expect, gram]

theorem conditioning (hd : m ≤ d) (hm : m^2 ≤ d*b) (f : Tape n → ℝ) :
    (𝔼 S ∈ L, (𝔼 r, f (fixSet h s S r))^2) ≤ ((4:ℝ)^b) * 𝔼 r, (f r)^2 := by
  let g := fun S ↦ 𝔼 r, f (fixSet h s S r)
  let G := mixDensity h s m g
  have hb : (𝔼 r, (G r)^2) ≤ ((4:ℝ)^b) * 𝔼 S ∈ L, (g S)^2 := mix_bound h s hd hm g
  have he : (𝔼 r, G r * f r) = 𝔼 S ∈ L, (g S)^2 := by
    unfold G mixDensity
    simp_rw [Finset.expect_mul, mul_assoc]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun S _ ↦ ?_
    rw [← Finset.mul_expect, integrate, pow_two]
  have hp : 0 ≤ 𝔼 r, ((G r)^2 - (2*((4:ℝ)^b)) * (G r * f r) +
      ((4:ℝ)^b)^2 * (f r)^2) := by
    refine Finset.expect_nonneg fun r _ ↦ ?_
    nlinarith [sq_nonneg (G r - ((4:ℝ)^b)*f r)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, ← Finset.mul_expect, he] at hp
  change (𝔼 S ∈ L, (g S)^2) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^b)
  linarith only [hp, hb]

variable {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (D : Observer g n p) (χ : ProbComp (ZMod q))

noncomputable def residual (S : Groups d) (s : Bits n) :=
  𝔼 r, responseAt g p D χ s (pin d s (fixSet h s S r))

theorem square (hd : m ≤ d) (hm : m^2 ≤ d*b) :
    (𝔼 s, 𝔼 S ∈ L, (residual h g p D χ S s)^2) ≤
      ((4:ℝ)^b) * energy g p D χ d := by
  rw [energy, Finset.mul_expect]
  exact Finset.expect_le_expect fun s _ ↦
    conditioning h s hd hm (fun r ↦ responseAt g p D χ s (pin d s r))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
