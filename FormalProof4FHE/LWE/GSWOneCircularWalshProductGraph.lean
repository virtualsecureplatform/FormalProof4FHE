import FormalProof4FHE.LWE.GSWOneCircularWalshProductSpectrum

/-! # Walsh supports determined by a subset of coordinates -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

section

variable {G : Type} [AddCommGroup G] {n r t : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)

/-- Each nonzero frequency can be reconstructed from its coordinates
outside I. The reconstruction may be nonlinear. -/
def Determines (I : Coords) (Z : Finset K) : Prop :=
  ∀ u ∈ Z, ∀ v ∈ Z, (∀ i ∉ I, u i = v i) → u = v

def Omits (r : ℕ) (f : Fn) := ∃ I : Coords, r ≤ I.card ∧ Determines I (spectrum f)

theorem product_mass (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (I : Coords) (Z : Finset K) (hi : Determines I Z) :
    (∑ w ∈ Z, ∏ i, coin (z i) (w i)) ≤ ∏ i ∈ I, heavier (z i) := by
  let A := Iᶜ
  let f := fun (w : K) (i : A) ↦ w i
  have hin : Set.InjOn f (↑Z) := by
    intro u hu v hv he
    exact hi u hu v hv (fun i h ↦ congrFun he ⟨i,Finset.mem_compl.mpr h⟩)
  have htot : (∑ a : A → Bool, ∏ i : A, coin (z i) (a i)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : A) b ↦ coin (z i) b)]
    simp only [coin_sum (hz _),Finset.prod_const_one]
  have ha : (∑ w ∈ Z, ∏ i ∈ A, coin (z i) (w i)) ≤ 1 := by
    rw [← htot]
    refine Finset.sum_le_sum_of_injOn f hin (Finset.subset_univ _) ?_ ?_
    · intro w _
      exact (Finset.prod_coe_sort A (fun i ↦ coin (z i) (w i))).ge
    exact fun _ _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ coin_nonneg _ _)
  refine le_trans ?_ (mul_le_of_le_one_right
    (Finset.prod_nonneg (fun i (_ : i ∈ I) ↦ heavier_nonneg (z i))) ha)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl I]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ ↦ coin_nonneg _ _) (fun _ _ ↦ heavier_le _ _))
    (Finset.prod_nonneg (fun _ _ ↦ coin_nonneg _ _))

variable [Fintype G]

theorem signal_power (χ : Dual) (T : Fin n → G) {f : Fn} (hf : ∀ s, |f s| ≤ 1)
    (hr : Omits r f) : ‖signal χ T f‖^(2*t) ≤ envelope r t (χ ∘ T) := by
  obtain ⟨I,hi,he⟩ := hr
  have ha := (signal_sq χ T f hf).trans
    (product_mass (χ ∘ T) (fun i ↦ χ.norm_apply (T i)) I _ he)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) ha _).trans (product_le _ I hi)

theorem from_power {u h : ℕ} {a : ℝ}
    (hr : u*2^(h+1) ≤ r) (ha : a^(2^(h+1)) ≤ (1/2:ℝ)^r) :
    a ≤ (1/2:ℝ)^u := by
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(h+1) ≠ 0) (by positivity)
  rw [← pow_mul]
  exact ha.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)

theorem signal_mean (χ : Dual) {b u h : ℕ} (ho : 2^h < addOrderOf χ)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : u*2^(h+1) ≤ r)
    (F : (Fin n → G) → Fn) (hf : ∀ T s, |F T s| ≤ 1) (hi : ∀ T, Omits r (F T)) :
    (𝔼 T, ‖signal χ T (F T)‖) ≤ (1/2:ℝ)^u := by
  refine from_power hr ((NativeCube.mean_power _ _).trans ?_)
  refine le_trans ?_ (envelope_mean χ ho ht hb hn)
  apply Finset.expect_le_expect
  intro T _
  rw [pow_succ']
  exact signal_power χ _ (hf T) (hi T)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
