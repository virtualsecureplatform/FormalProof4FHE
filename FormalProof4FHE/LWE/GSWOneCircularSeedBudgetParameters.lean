import FormalProof4FHE.LWE.GSWOneCircularSeedBudgetProjection

/-! # Size constraints and two explicit choices of depth -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalDepth (observe)
open OuterLWE (value Close)
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalFifteen (price)
open PrecisionBudget (span)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Layout Place encode belongs free)

/-! ## A quantitative tradeoff between block size and number of complete levels -/

section

open FreeSet (rounds)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

def digits (k : ℕ) := 2 * rounds k + 2 * Nat.log 2 (rounds k) + 12

def extra (k : ℕ) := 128 * span k ^ 2 * rounds k ^ 2

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D₀" => aux k
local notation "w" => width (FreeSet.index k)
local notation "L" => span k
local notation "r" => rounds k
local notation "u" => Nat.log 2 (rounds k)
local notation "h" => digits k

theorem sizeBound : N+1 ≤ 2^(5*L+7) := by
  have hl : k+1 ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
  rw [size_eq]
  have hm : 1 ≤ (k+1)^5 := Nat.one_le_pow _ _ (by omega)
  refine le_trans (b := 4*(k+1)^5) (by omega) ?_
  calc
    _ ≤ 2^2 * (2^(L+1))^5 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hl 5)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem digits_bound : 256 * L^2 * r^2 ≤ 2^h := by
  have ha : L ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hb : r ≤ 2^(u+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  calc
    _ ≤ 2^8 * (2^(r+1))^2 * (2^(u+1))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) (Nat.pow_le_pow_left hb _)
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      unfold digits
      congr 1
      omega

theorem slots (hr : 1 ≤ r) :
    extra k + (5*L+7)*D₀ + 2*w + 1 ≤ 2^h := by
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have hw := FreeSet.above k hr
  have h₁ : (5*L+7) * (2*r*w) ≤ 96*L^2*r^2 := by
    refine (Nat.mul_le_mul (show 5*L+7 ≤ 12*L by omega) (Nat.mul_le_mul_left _ hw)).trans ?_
    exact le_of_eq (by ring)
  have h₂ : 2*w ≤ 8*L^2*r^2 := by
    refine (Nat.mul_le_mul_left 2 hw).trans ?_
    rw [show 2*(4*(L*r)) = 8*(L*r) by ring, mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.le_self_pow (by decide) _))
  have h₃ : 1 ≤ L^2*r^2 := Nat.succ_le_of_lt (by positivity)
  unfold extra FreeSet.aux
  refine le_trans ?_ (digits_bound k)
  linarith

theorem capacity {j a b : ℕ} (hr : 1 ≤ r) (hj : j ≤ k) (hb : b ≤ extra k)
    (ha : h * (a+2) ≤ 5 * span j) : Fits k j a b := by
  let d := b + (5*L+7)*D₀ + 2*w
  have hn : dimension j ≤ N := by
    rw [size_eq,size_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hj) _)
  have hu : d+1 ≤ 2^h := by
    have := slots k hr
    unfold d
    omega
  have hd : (d+1)^(a+2) ≤ dimension j := by
    refine (Nat.pow_le_pow_left hu _).trans ?_
    rw [← pow_mul,size_eq]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans ?_
    rw [mul_comm 5, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero j)) _).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hd' : d ≤ free j (a+2) := by
    have := (Nat.le_nthRoot_iff (show a+2 ≠ 0 by omega)).mpr hd
    unfold free
    omega
  unfold Fits Enough
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hd')
  unfold d
  rw [pow_add,pow_add,pow_mul 2 (5*L+7) D₀]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((Nat.succ_le_succ hn).trans (sizeBound k)) _))

def available (j : ℕ) := 5 * span j / digits k - 2

theorem covers {j : ℕ} (hr : 1 ≤ r) (hj : j ≤ k) (hs : 2*h ≤ 5 * span j) :
    Fits k j (available k j) (extra k) := by
  have hp : 0 < h := by unfold digits; omega
  refine capacity k hr hj le_rfl ?_
  rw [available,Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hp).mpr hs),Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

end

end

/-! ## Explicit choices for a small block and for the whole key -/

section

open FreeSet (rounds)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

def localIndex (k : ℕ) := 2^(rounds k ^ 2)
def localDepth (k : ℕ) := 2 * rounds k
def globalDepth (k : ℕ) := available k k

section

variable (k : ℕ)
local notation "r" => rounds k
local notation "u" => Nat.log 2 (rounds k)
local notation "h" => digits k
local notation "j" => localIndex k

theorem local_size : r^2 ≤ span j := Nat.le_log_of_pow_le (by decide) (Nat.le_succ _)

theorem scale (hr : 16 ≤ r) (hu : 8*(2*u+12) ≤ r) :
    h * (localDepth k + 2) ≤ 5*r^2 := by
  have ht : 8*h ≤ 17*r := by unfold digits; omega
  unfold localDepth
  nlinarith only [Nat.mul_le_mul_right (2*r+2) ht,Nat.mul_le_mul_right r hr]

theorem upper : 2 * dimension j ≤ 2^(5*r^2+7) := by
  rw [size_eq,localIndex]
  have hp : 0 < 2^(r^2) := by positivity
  calc
    _ ≤ 2 * (2 * (2^(r^2+1))^5) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by rw [pow_succ 2 (r^2)]; omega) 5))
    _ = _ := by rw [← pow_mul,← pow_succ',← pow_succ']; congr 1; omega

end

theorem small (b : ℕ) : ∀ᶠ i in atTop, (2 * dimension (localIndex i))^b ≤ i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 1),
    FreeSet.sparsity (b+1)] with i hi hs
  have hp : (5*rounds i^2+7)*b+1 ≤ span i := by
    have ht : 5*rounds i^2+7 ≤ 128*rounds i^3 := by
      nlinarith [Nat.pow_le_pow_right hi (show 2 ≤ 3 by decide),Nat.one_le_pow 2 _ hi]
    unfold FreeSet.amount at hs
    nlinarith only [hs,Nat.mul_le_mul_right b ht,ht]
  have he := (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero i))
  refine (Nat.pow_le_pow_left (upper i) b).trans ?_
  rw [← pow_mul]
  rw [pow_succ] at he
  omega

theorem below : ∀ᶠ i in atTop, localIndex i ≤ i := by
  filter_upwards [small 1] with i hi
  rw [pow_one,size_eq] at hi
  have := Nat.le_self_pow (by decide : 5 ≠ 0) (localIndex i + 1)
  omega

theorem later : ∀ᶠ i in atTop, digits i * (localDepth i + 2) ≤ 5*span (localIndex i) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),
    FreeSet.growing.eventually (IntervalBits.band_small 2),
    FreeSet.growing.eventually (IntervalBits.log_grows.eventually (eventually_ge_atTop 8))]
    with i hi hb hu
  refine (scale i hi ?_).trans (Nat.mul_le_mul_left _ (local_size i))
  unfold IntervalBits.band at hb
  nlinarith [Nat.pow_le_pow_right (show 0 < Nat.log 2 (rounds i)+1 by omega)
    (show 3 ≤ 4 by decide)]

theorem local_fits : ∀ᶠ i in atTop, Fits i (localIndex i) (localDepth i) (extra i) := by
  filter_upwards [FreeSet.ready,below,later] with i hi hj hu
  exact capacity i hi.2.1 hj le_rfl hu

theorem full_fits : ∀ᶠ i in atTop, Fits i i (globalDepth i) (extra i) := by
  filter_upwards [FreeSet.ready,below,later] with i hi hj hu
  refine covers i hi.2.1 le_rfl ((le_trans ?_ hu).trans ?_)
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.succ_le_succ hj))

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedBudget
