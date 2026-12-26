import FormalProof4FHE.LWE.GSWOneCircularNativeBalanceBound

/-! # A parity layout with O(log² n) groups -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLogGroups
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeShort (ratio)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-! ## A square number of groups -/

section

noncomputable def side (c n : ℕ) := ⌈128*(c:ℝ)*(1+Real.log (n+1))⌉₊

noncomputable def groups (c n : ℕ) := side c n ^ 2

noncomputable def free (c n : ℕ) := Nat.sqrt n / side c n - 1

noncomputable def slots (c n : ℕ) := groups c n * (free c n+1)^2

theorem side_low (c n : ℕ) :
    128*(c:ℝ)*(1+Real.log (n+1)) ≤ side c n := Nat.le_ceil _

theorem side_high (c n : ℕ) :
    (side c n:ℝ) ≤ (128*(c:ℝ)+1)*(1+Real.log (n+1)) := by
  have hn := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  have h := Nat.ceil_lt_add_one (show 0 ≤ 128*(c:ℝ)*(1+Real.log (n+1)) by positivity)
  unfold side
  linarith

theorem side_large {c : ℕ} (hc : 0 < c) (n : ℕ) : 16 ≤ side c n := by
  have hn := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  have h : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hl : (16:ℝ) ≤ side c n := by
    nlinarith [side_low c n]
  exact_mod_cast hl

theorem side_small (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, side c n ^ 3 ≤ Nat.sqrt n := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_atTop (show 0 < (1/6:ℝ) by norm_num)).const_mul_left
    (3*(128*(c:ℝ)+1))).eventuallyLE
  filter_upwards [ht.eventually h,(Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 1),eventually_ge_atTop 2] with n h₁ h₂ h₃
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h₃
  change 1 ≤ Real.log n at h₂
  have h₄ : Real.log (n+1) ≤ 2*Real.log n := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      (Real.log_le_log (show (0:ℝ) < n+1 by positivity)
        (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith))
  have h₅ : (side c n:ℝ) ≤ (n:ℝ)^((1:ℝ)/6) := by
    apply (side_high c n).trans
    calc
      _ ≤ (128*(c:ℝ)+1)*(3*Real.log n) := by gcongr; linarith
      _ = 3*(128*(c:ℝ)+1)*Real.log n := by ring
      _ ≤ _ := by
        refine (le_abs_self _).trans ?_
        simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/6))] using h₁
  have h₆ := pow_le_pow_left₀ (by positivity) h₅ 6
  rw [← Real.rpow_mul_natCast (by positivity),show 1/6*(↑(6:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at h₆
  rw [Nat.le_sqrt,← sq,← pow_mul]
  exact_mod_cast h₆

end

/-! ## Bounds on the occupied positions -/

section

variable {c n D : ℕ}
local notation "L" => side c n
local notation "B" => groups c n
local notation "M" => (free c n+1)
local notation "Q" => slots c n

theorem width_le (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) : B ≤ Nat.sqrt n / L :=
  (Nat.le_div_iff_mul_le (by have := side_large hc n; omega)).mpr (by
    rw [groups,← pow_succ]; exact h)

theorem side_le (hc : 0 < c) : L ≤ B := by
  have hl := side_large hc n
  rw [groups,sq]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem width_eq (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) : M = Nat.sqrt n / L := by
  have := (side_large hc n).trans ((side_le (n := n) hc).trans (width_le h hc))
  exact Nat.sub_add_cancel (by omega)

theorem slots_eq : Q = (L*M)^2 := by
  rw [slots,groups,mul_pow]

theorem cover (h : L^3 ≤ Nat.sqrt n) (hc : 0 < c) :
    16 ≤ M ∧ B ≤ M ∧ 0 < Q ∧ Q ≤ n ∧ n+1 ≤ B*(M+1)^2 ∧ Nat.sqrt n ≤ 2*L*M := by
  have hl := side_large hc n
  have h₁ : B ≤ M := (width_eq h hc).symm ▸ width_le h hc
  have hm := hl.trans ((side_le (n := n) hc).trans h₁)
  have hh : 0 < L := by omega
  have h₂ : L * M ≤ Nat.sqrt n := by
    rw [width_eq h hc]
    exact Nat.mul_div_le _ _
  have h₃ : Nat.sqrt n < L * (M+1) := by
    rw [width_eq h hc]
    exact Nat.lt_mul_div_succ _ hh
  refine ⟨hm,h₁,?_,?_,?_,?_⟩
  · rw [slots_eq]
    exact pow_pos (Nat.mul_pos hh (by omega)) _
  · rw [slots_eq,sq,← Nat.le_sqrt]
    exact h₂
  · rw [groups,← mul_pow]
    exact (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left h₃ _)
  · refine h₃.le.trans ?_
    rw [mul_comm 2 L,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLogGroups
