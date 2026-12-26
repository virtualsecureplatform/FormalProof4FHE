import FormalProof4FHE.LWE.GSWOneCircularProjectionSizeSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeWindowQuestions
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree

/-! # Choosing a moment for each binary LWE dimension -/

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

/-! ## A dimension-dependent price for all orientation queries -/

section

def divisor (D : ℕ → ℕ) (i : ℕ) := 2*ProjectionSize.length D i + (i+1)
def ratio (D : ℕ → ℕ) (i : ℕ) := (i+1)^5 / divisor D i
def price (D : ℕ → ℕ) (i : ℕ) := Nat.log 2 (ratio D i) / 2 - 4
def rounds (D : ℕ → ℕ) (i : ℕ) := 2*(OrientationBudget.price D i + 4)
def bins (D : ℕ → ℕ) (i : ℕ) := 2^(OrientationBudget.price D i - 4)

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "κ" => k+1
local notation "g" => ProjectionSize.length D k
local notation "j" => atRoot k
local notation "A" => OrientationBudget.price D k
local notation "m" => 2^(rounds D k)

local notation "L" => divisor D k
local notation "R" => ratio D k
local notation "hdim" => D (atRoot k) ≤ dimension (atRoot k)

theorem round_cost : (16*2^A)^2 = m := by
  rw [rounds,mul_comm 2,pow_mul,pow_add,mul_comm 16]
  rfl

theorem fit : Fit m A ((A:ℝ)/((m:ℕ):ℝ)) := by
  have hr : (16*2^A)^2 ≤ m := (round_cost k D).le
  have hm : 0 < (m:ℕ) := by positivity
  refine ⟨hm,by positivity,?_,div_mul_cancel₀ _ (by positivity),Or.inr hr⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have hp := Nat.lt_two_pow_self (n := A)
  have ht := Nat.le_self_pow (by decide : 2 ≠ 0) (16*2^A)
  exact_mod_cast (show 2*A ≤ m by omega)

theorem divisor_pos : 0 < L := by unfold divisor; positivity

theorem divisor_le (hs : hdim) (hk : 9 ≤ k) : L^2 ≤ 2^28*κ^7 := by
  have hg : g^2 ≤ 4*9^7*κ^7 := by
    have he : g ≤ 2*(j+1)^7 := by
      refine (Nat.mul_le_mul_left (width j) hs).trans ?_
      rw [dim_formula]
      unfold width scale
      exact le_of_eq (by ring)
    calc
      _ ≤ (2*(j+1)^7)^2 := Nat.pow_le_pow_left he _
      _ = 4*((j+1)^2)^7 := by ring
      _ ≤ 4*(9*κ)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (PrecisionGates.at_root k hk) _)
      _ = _ := by ring
  have hu : κ^2 ≤ κ^7 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 8*g^2+2*κ^2 := by unfold divisor; nlinarith [sq_nonneg ((2:ℤ)*g-κ)]
    _ ≤ 8*(4*9^7*κ^7) + 2*κ^7 := Nat.add_le_add (Nat.mul_le_mul_left _ hg)
      (Nat.mul_le_mul_left _ hu)
    _ = (8*(4*9^7)+2)*κ^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem minimum (hs : hdim) (hk : 2^20 ≤ κ) : 2^16 ≤ R := by
  rw [ratio,Nat.le_div_iff_mul_le (divisor_pos k D)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (Nat.zero_le _)
  rw [mul_pow]
  calc
    _ ≤ (2^16)^2*(2^28*κ^7) := Nat.mul_le_mul_left _
      (divisor_le k D hs (by norm_num at hk; omega))
    _ = (2^20)^3 * κ^7 := by ring
    _ ≤ κ^3 * κ^7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
    _ = _ := by ring

theorem maximum : R ≤ κ^4 := by
  apply le_of_mul_le_mul_right _ (show 0 < κ by omega)
  have hh : κ ≤ L := Nat.le_add_left _ _
  exact (Nat.mul_le_mul_left _ hh).trans ((Nat.div_mul_le_self _ _).trans_eq (by ring))

end

end

/-! ## Fitting the projected digits and the moment into the original parameters -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "N" => dimension k
local notation "κ" => k+1
local notation "g" => ProjectionSize.length D k
local notation "A" => OrientationBudget.price D k
local notation "m" => 2^(rounds D k)

local notation "R" => ratio D k

theorem range (hr : 2^16 ≤ R) : 4 ≤ A ∧ m ≤ R ∧ R < 4*m := by
  have hh : 16 ≤ Nat.log 2 R := Nat.le_log_of_pow_le (by decide) hr
  refine ⟨by unfold OrientationBudget.price; omega,?_,?_⟩
  · refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (Nat.pow_log_le_self 2 (by omega))
    unfold rounds OrientationBudget.price
    omega
  rw [show 4 = 2^2 from rfl,← pow_add]
  refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le ?_
  apply Nat.pow_le_pow_right (by decide)
  unfold rounds OrientationBudget.price
  omega

theorem reserve (hr : 2^16 ≤ R) : m * (2*g+k) ≤ κ^5 := by
  refine le_trans (Nat.mul_le_mul (range k D hr).2.1 ?_) (Nat.div_mul_le_self _ _)
  unfold divisor
  omega

theorem enough (hr : 2^16 ≤ R) : ProjectionSize.Enough k (rounds D k) := by
  have hm := (range k D hr).2.1.trans (maximum k D)
  have hn : κ^4 ≤ κ^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 0 < κ^5 := by positivity
  have ht : m+1 ≤ N+1 := by rw [dim_formula]; omega
  exact ht.trans ((NativeBias.available k).trans (Nat.le_mul_of_pos_right _
    (by unfold narrowPrecision scale; positivity)))

theorem lower (hr : 2^16 ≤ R) : 4 ≤ A := (range k D hr).1

theorem upper (hr : 2^16 ≤ R) : A ≤ 2*κ ∧ bins D k ≤ κ^2 := by
  have hm := (range k D hr).2.1.trans (maximum k D)
  have he : 16*2^A ≤ κ^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (Nat.zero_le _)
    rw [round_cost]
    exact hm.trans_eq (by ring)
  have hu : 2^A ≤ κ^2 := by omega
  have hh := hu.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := κ)).le _)
  rw [← pow_mul,mul_comm κ 2] at hh
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh,
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans hu⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
