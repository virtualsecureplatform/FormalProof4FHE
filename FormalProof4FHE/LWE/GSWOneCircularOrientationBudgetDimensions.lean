import FormalProof4FHE.LWE.GSWOneCircularOrientationBudgetGroups

/-! # Explicit group counts under three binary LWE dimensions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot square_bound)
open NativeWindow (Clean Shared)
open ProjectionSize (Feasible)
open NativeDisclosure (restored)
open NativeLevel (Fit)

/-! ## The number of groups in terms of the auxiliary projection length -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "κ" => k+1
local notation "A" => OrientationBudget.price D k
local notation "m" => 2^(rounds D k)

local notation "L" => divisor D k
local notation "R" => ratio D k

local notation "w" => bins D k

theorem bins_range (hr : 2^16 ≤ R) :
    (2^8*w)^2 * L ≤ κ^5 ∧ κ^5 < (2^9*w)^2 * L := by
  obtain ⟨hl,hu,hv⟩ := OrientationBudget.range k D hr
  have h1 : (2^8*w)^2 = (m:ℕ) := by
    rw [bins,← pow_add,← pow_mul]
    exact congrArg (2^·) (show (8 + (A-4))*2 = rounds D k by unfold rounds; omega)
  have h2 : (2^9*w)^2 = 4*(m:ℕ) := by
    rw [← h1]; ring
  rw [h1,h2,← Nat.le_div_iff_mul_le (divisor_pos k D),
    ← Nat.div_lt_iff_lt_mul (divisor_pos k D)]
  exact ⟨hu,hv⟩

/-- The exponent e measures the square of the projection length.
The fourth power of the number of groups has complementary exponent 10−e. -/
theorem bins_power (hr : 2^16 ≤ R) {e b : ℕ} (he : κ^e ≤ L^2)
    (hu : L^2 ≤ 2^28*κ^e) (hb : b + e = 10) :
    (2^8*w)^4 ≤ κ^b ∧ κ^b < (2^16*w)^4 := by
  have h := bins_range k D hr
  have hk : 0 < κ^e := by positivity
  have hv : κ^b * κ^e = (κ^5)^2 := by rw [← pow_add,hb,← pow_mul]
  constructor
  · apply le_of_mul_le_mul_right _ hk
    calc
      _ ≤ (2^8*w)^4*L^2 := Nat.mul_le_mul_left _ he
      _ = ((2^8*w)^2 * L)^2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left h.1 _).trans_eq hv.symm
  apply lt_of_mul_lt_mul_right _ hk.le
  calc
    _ = (κ^5)^2 := hv
    _ < ((2^9*w)^2 * L)^2 := Nat.pow_lt_pow_left h.2 (by decide)
    _ = (2^9*w)^4*L^2 := by ring
    _ ≤ (2^9*w)^4*(2^28*κ^e) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

end

/-! ## Rates at the native, cubic and twice-word-width dimensions -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "κ" => k+1
local notation "g" => ProjectionSize.length D k
local notation "j" => atRoot k

local notation "L" => divisor D k

open Tangent.Clique.Direct.Reorder.Block
open PrecisionGates (twoWidths twoWidths_fits)

theorem power (hs : ∀ i, D i ≤ dimension i) (hk : 2^20 ≤ κ) {e b : ℕ}
    (he : e ≤ 5) (hb : b + (e+2) = 10)
    (hl : (j+1)^e ≤ D j) (hu : D j ≤ 2*(j+1)^e) :
    (2^8*bins D k)^4 ≤ κ^b ∧ κ^b < (2^16*bins D k)^4 := by
  have h1 : κ ≤ (j+1)^2 := by nlinarith [square_bound k]
  have h2 : (j+1)^2 ≤ 9*κ := PrecisionGates.at_root k (by norm_num at hk; omega)
  have h3 : (j+1)^(e+2) ≤ g := by
    rw [ProjectionSize.length,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ hl
  have h4 : g ≤ 2*(j+1)^(e+2) := by
    rw [ProjectionSize.length,pow_add]
    refine (Nat.mul_le_mul_left (width j) hu).trans_eq ?_
    unfold width scale
    ring
  have h5 : κ ≤ (j+1)^(e+2) := h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h6 : (j+1)^(e+2) ≤ L ∧ L ≤ 5*(j+1)^(e+2) := by unfold divisor; omega
  apply bins_power k D (minimum k D (hs _) hk) _ _ hb
  · calc
      _ ≤ ((j+1)^2)^(e+2) := Nat.pow_le_pow_left h1 _
      _ = ((j+1)^(e+2))^2 := by rw [← pow_mul,← pow_mul,mul_comm 2]
      _ ≤ _ := Nat.pow_le_pow_left h6.1 _
  calc
    _ ≤ (5*(j+1)^(e+2))^2 := Nat.pow_le_pow_left h6.2 _
    _ = 25*((j+1)^2)^(e+2) := by
      rw [mul_pow,show 5^2 = 25 from rfl,← pow_mul,← pow_mul,show (e+2)*2 = 2*(e+2) by omega]
    _ ≤ 25*(9*κ)^(e+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = 25*9^(e+2)*κ^(e+2) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left 25 (Nat.pow_le_pow_right (by decide)
        (show e+2 ≤ 7 by omega))).trans (by decide))

theorem native_count (hk : 2^20 ≤ κ) :
    (2^8*bins dimension k)^4 ≤ κ^3 ∧ κ^3 < (2^16*bins dimension k)^4 := by
  apply power k dimension (fun _ ↦ le_rfl) hk (e := 5) le_rfl rfl
  · rw [dim_formula]; omega
  exact (dim_formula _).le

theorem cubic_count (hk : 2^20 ≤ κ) :
    (2^8*bins cubic k)^4 ≤ κ^5 ∧ κ^5 < (2^16*bins cubic k)^4 := by
  apply power k cubic fits hk (e := 3) (by decide) rfl le_rfl
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem twoWidths_count (hk : 2^20 ≤ κ) :
    (2^8*bins twoWidths k)^4 ≤ κ^6 ∧ κ^6 < (2^16*bins twoWidths k)^4 := by
  apply power k twoWidths twoWidths_fits hk (e := 2) (by decide) rfl _ le_rfl
  exact Nat.le_mul_of_pos_left _ (by decide)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
