import FormalProof4FHE.LWE.GSWOneCircularWalshMatchSecurity

/-! # Resampling arbitrary rows of the random projection -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProfile

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open WalshBand (band part cut_bound oneNorm oneNorm_mean middle contrast retained)

/-! ## Averaging the two Walsh amplitudes of one random phase -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

omit [Fintype G] in
theorem contains_neg (χ : Dual) (x : G) (hx : χ x ≠ 1)
    (m : ℕ) (h : χ x ^ (2^m) = 1) : ∃ y, χ y = -1 := by
  induction m with
  | zero => simp [hx] at h
  | succ m ih =>
    rw [pow_succ,pow_mul] at h
    rcases sq_eq_one_iff.mp h with he|he
    · exact ih he
    exact ⟨(2^m : ℕ) • x,by rw [χ.map_nsmul_eq_pow,he]⟩

omit [Fintype G] in
theorem symmetry {m : ℕ} (hg : ∀ x : G, (2^m : ℕ) • x = 0)
    (χ : Dual) (ho : 2 < addOrderOf χ) : ∃ y, χ y = -1 := by
  have hh : ∃ x, χ x ≠ 1 := by
    by_contra! h
    have he : χ = 0 := AddChar.ext _ _ fun x ↦ (h x).trans (AddChar.zero_apply x).symm
    simp [he] at ho
  obtain ⟨x,hx⟩ := hh
  exact contains_neg χ x hx m (by rw [← χ.map_nsmul_eq_pow,hg]; simp)

noncomputable def amplitude (z : ℂ) (b : Bool) := ‖(1 + sign b * z) / 2‖

theorem both {χ : Dual} (hn : ∃ y, χ y = -1) :
    (𝔼 x, amplitude (χ x) true) = 𝔼 x, amplitude (χ x) false := by
  obtain ⟨y,hy⟩ := hn
  apply Fintype.expect_equiv (Equiv.addLeft y)
  intro x
  simp [amplitude,sign,χ.map_add_eq_mul,hy]

theorem shrink (χ : Dual) (ho : 2 < addOrderOf χ) (hn : ∃ y, χ y = -1) :
    (∑ b, (𝔼 x, amplitude (χ x) b)^2) ≤ 41/48 := by
  have h : (𝔼 x, oneNorm (χ x))^2 ≤ 41/24 :=
    (NativeCube.mean_power 1 _).trans (oneNorm_mean χ ho)
  have he : (𝔼 x, oneNorm (χ x)) = (𝔼 x, amplitude (χ x) false) +
      (𝔼 x, amplitude (χ x) false) := by
    change (𝔼 x, ∑ b, amplitude (χ x) b) = _
    rw [Finset.expect_sum_comm,Fintype.sum_bool,both hn]
  rw [he] at h
  rw [Fintype.sum_bool,both hn]
  linarith

end

/-! ## Resampling a chosen block of rows -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "K" => Bits n
local notation "Rows" => Fin n → G
local notation "Block" => Finset (Fin n)

def refresh (I : Block) (U T : Rows) : Rows :=
  fun i ↦ if i ∈ I then U i - T i else T i

omit [Fintype G] in
theorem unchanged (I : Block) (U T : Rows) : ∀ i ∉ I, refresh I U T i = T i :=
  fun _ hi ↦ ite_eq_right hi

omit [Fintype G] in
theorem twice (I : Block) (U T : Rows) : refresh I U (refresh I U T) = T := by
  ext i
  by_cases h : i ∈ I <;> simp [refresh,h]

noncomputable def localMean (χ : Dual) (T : Rows) (I : Block) (i : Fin n) (b : Bool) :=
  if i ∈ I then (𝔼 x, amplitude (χ x) b) else amplitude (χ (T i)) b

theorem mean_factor (χ : Dual) (T : Rows) (I : Block) (w : K) :
    (𝔼 U, ‖factor (χ ∘ refresh I U T) w‖) = ∏ i, localMean χ T I i (w i) := by
  let g := fun i x ↦ amplitude (χ (if i ∈ I then x - T i else T i)) (w i)
  simp only [factor,norm_prod,Function.comp_apply,refresh]
  change (𝔼 U : Rows, ∏ i, g i (U i)) = _
  rw [product_mean g]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · simp only [g,hi,ite_true,localMean]
    exact Fintype.expect_equiv (Equiv.subRight (T i)) _ _ (fun _ ↦ rfl)
  simp [g,hi,localMean]

theorem mean_square (χ : Dual) (ho : 2 < addOrderOf χ) (hn : ∃ y, χ y = -1)
    (T : Rows) (I : Block) :
    (∑ w, (𝔼 U, ‖factor (χ ∘ refresh I U T) w‖)^2) ≤ (41/48:ℝ)^I.card := by
  simp only [mean_factor,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i b ↦ localMean χ T I i b ^ 2)]
  calc
    _ ≤ ∏ i, if i ∈ I then 41/48 else (1:ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
      intro i _
      by_cases h : i ∈ I
      · simpa only [localMean,h,ite_true] using! shrink χ ho hn
      simp only [localMean,h,ite_false]
      exact (coin_sum (χ.norm_apply (T i))).le
    _ = _ := by
      rw [Finset.prod_ite_mem Finset.univ I (fun _ ↦ (41/48:ℝ)),Finset.univ_inter,
        Finset.prod_const]

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProfile
