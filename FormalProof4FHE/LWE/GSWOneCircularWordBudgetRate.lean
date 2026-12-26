import FormalProof4FHE.LWE.GSWOneCircularWordBudgetWeight

/-! # An explicit answer budget at the native parameters -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot smaller)
open Finset
open WordDither (Ready Local)
open NativeWord (ones select)

/-! ## Logarithmic cost per selected word -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k

open HelperEntropy (displacement)

local notation "κ" => k+1
local notation "auxWidth" => width (atRoot k)

def depth (i : ℕ) := width i - width (atRoot i)
def loss (i : ℕ) := width i - depth i + i + 1
def digits (i : ℕ) := Nat.log 2 (i+1)
def slack (i : ℕ) := Nat.log 2 (digits i + 1) / 2
def rate (i : ℕ) := 2*digits i - slack i - 8
def period (i : ℕ) := 4*2^rate i
def budget (i : ℕ) := (rate i - 5)*(i+1)^5

theorem aux_le : auxWidth ≤ 25*κ := by
  change (atRoot k + 1)^2 ≤ _
  unfold atRoot
  have h : k.sqrt^2 ≤ k := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  nlinarith [Nat.sqrt_le_self k]

theorem high_enough (hk : 29 ≤ κ) : 4*κ ≤ depth k := by
  have hw : W = κ^2 := rfl
  unfold depth
  rw [hw]
  nlinarith [Nat.sub_add_cancel (show auxWidth ≤ κ^2 by nlinarith [aux_le k]),aux_le k]

theorem shift_bound : 2^depth k ≤ displacement k := by
  have hn : 1 ≤ N := by rw [dim_formula]; exact Nat.succ_le_of_lt (by positivity)
  exact (Nat.le_mul_of_pos_left (HelperEntropy.padding k) hn).trans (Nat.le_add_right _ _)

theorem loss_le : loss k ≤ 26*κ := by
  unfold loss depth
  have := aux_le k
  omega

theorem slack_le : slack k ≤ digits k := by
  have := Nat.log_lt_self 2 (by positivity : digits k + 1 ≠ 0)
  unfold slack
  omega

theorem digits_le : digits k + 1 ≤ κ := Nat.log_lt_self _ (by omega)

theorem enough (hk : 2^15 ≤ κ) : 15 ≤ digits k :=
  Nat.le_log_of_pow_le (by decide) hk

theorem rate_le : rate k ≤ 2*(digits k + 1) := by unfold rate; omega

theorem rate_large (hk : 2^15 ≤ κ) : 5 ≤ rate k := by
  have := enough k hk
  have := slack_le k
  unfold rate
  omega

end

/-! ## Reserving enough words for the character estimate -/

section

variable (k : ℕ)

local notation "κ" => k+1

theorem period_le (hk : 2^15 ≤ κ) :
    64 * period k * 2^slack k ≤ κ^2 := by
  have he : rate k + slack k + 8 = 2 * digits k := by
    unfold rate
    have := enough k hk
    have := slack_le k
    omega
  calc
    _ = 2^(rate k + slack k + 8) := by rw [period,pow_add,pow_add]; ring
    _ = (2^digits k)^2 := by rw [he,mul_comm,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _

theorem below (hk : 2^15 ≤ κ) : period k ≤ 2^depth k := by
  have ht := high_enough k (by norm_num at hk; omega)
  have he := rate_le k
  have hm := digits_le k
  rw [period,show 4 = (2:ℕ)^2 from rfl,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slack_bound : digits k + 1 ≤ 4*(2^slack k)^2 := by
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (digits k + 1)
  refine he.le.trans ?_
  rw [show 4 = (2:ℕ)^2 from rfl,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold slack; omega)

def reserve (i : ℕ) := 8*(period i)^2 * loss i

theorem reserve_le (hk : 2^15 ≤ κ) :
    reserve k * (digits k + 1) ≤ κ^5 := by
  calc
    _ ≤ 8*(period k)^2 * (26*κ) * (4*(2^slack k)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (loss_le k)) (slack_bound k)
    _ = 832 * ((period k * 2^slack k)^2 * κ) := by ring
    _ ≤ (64 * period k * 2^slack k)^2 * κ := by
      rw [mul_assoc 64,mul_pow 64, mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ (κ^2)^2 * κ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (period_le k hk) 2)
    _ = _ := by ring

end

/-! ## The joint budget at the native modulus and dimension -/

section

variable (k : ℕ)
local notation "W" => width k

local notation "κ" => k+1

theorem cost (hk : 2^15 ≤ κ) :
    budget k + loss k + rate k * reserve k + rate k * (κ)^4 ≤ rate k * (κ)^5 := by
  have hs : rate k * reserve k ≤ 2*κ^5 := by
    refine (Nat.mul_le_mul_right _ (rate_le k)).trans ?_
    rw [mul_assoc,mul_comm (digits k + 1)]
    exact Nat.mul_le_mul_left _ (reserve_le k hk)
  have ht : rate k * (κ)^4 ≤ 2*κ^5 := by
    rw [pow_succ _ 4,mul_comm (κ^4),← mul_assoc]
    exact Nat.mul_le_mul_right _ ((rate_le k).trans (Nat.mul_le_mul_left _ (digits_le k)))
  have he : loss k ≤ κ^5 := by
    rw [pow_succ _ 4]
    exact (loss_le k).trans (Nat.mul_le_mul_right _ ((show 26 ≤ κ by norm_num at hk; omega).trans
      (Nat.le_self_pow (by decide) _)))
  have hb : budget k + 5 * (κ)^5 = rate k * (κ)^5 := by
    rw [budget,← Nat.add_mul,Nat.sub_add_cancel (rate_large k hk)]
  omega

theorem fits (hk : 2^15 ≤ κ) : Ready W (depth k) (words k) (budget k) k := by
  have hh := high_enough k (by norm_num at hk; omega)
  refine ⟨by omega,Nat.sub_le _ _,rate k,period k,words k - reserve k,le_rfl,below k hk,?_,?_⟩
  · change words k - reserve k + reserve k ≤ _
    have he : reserve k * 2 ≤ κ^5 :=
      (Nat.mul_le_mul_left _ (show 2 ≤ digits k + 1 by have := enough k hk; omega)).trans
        (reserve_le k hk)
    have hu : (κ)^4 * 2 ≤ κ^5 := by
      rw [pow_succ _ 4]
      exact Nat.mul_le_mul_left _ (by norm_num at hk; omega)
    unfold words
    omega
  change budget k + loss k ≤ _
  rw [words,Nat.mul_sub,Nat.mul_sub]
  have := cost k hk
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.WordBudget
