import FormalProof4FHE.LWE.GSWOneCircularWalshStreamComparison

/-! # A growing number of outcomes per block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshStream

open Prediction
open Parity (combine)
open WalshProduct (signal comparison reserve height portion Ready row row_pay
  family ready exponent product_mean projection_le)

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open Filter Finset WalshWindow

/-! ## A sufficient fourth-power bound on the number of outcomes -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open WalshBand (term average pointwise contrast scale_cancel)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)

variable (k : ℕ)
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "u" => NativeAux.bits k + k
local notation "y" => k.sqrt + 1
variable {w : ℕ}

theorem sufficient (hr : readyAt) (hw : 0 < w) (ha : 2^60*w^4 ≤ y^3) :
    Fits k w := by
  have hx : 1024*w ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (by decide : 1024^4 ≤ 2^60)).trans
      (ha.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  refine ⟨hw,?_,?_⟩
  · have he : 8*w ≤ portion k := Nat.le_div_iff_mul_le (by decide : 0 < 128) |>.mpr
      (by omega)
    refine le_trans ?_ hr.moment
    unfold span period
    nlinarith only [Nat.pow_le_pow_left he 2]
  have hz : (u)+1 ≤ 4376*y^7 := by
    have := Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) y
    have := projection_le k
    omega
  have hy : y^2 ≤ 4*(k+1) := by
    nlinarith [show k.sqrt^2 ≤ k by rw [sq]; exact Nat.le_sqrt.mp le_rfl]
  rw [dim_formula]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^60)
  calc
    _ = 2^37 * (2^60*w^4) * ((u)+1) := by unfold window span denominator period; ring
    _ ≤ 2^37 * y^3 * (4376*y^7) := by gcongr
    _ = (2^37*4376) * (y^2)^5 := by ring
    _ ≤ (2^37*4376) * (4*(k+1))^5 := by gcongr
    _ ≤ _ := by rw [mul_pow]; nlinarith [(show 0 ≤ (k+1)^5 by omega)]

end

/-! ## Security with a growing number of possible outcomes per block -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open WalshBand (term average pointwise contrast scale_cancel)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)

variable (k : ℕ)
local notation "y" => k.sqrt + 1
variable {w : ℕ}

def states (i : ℕ) := Nat.sqrt (Nat.sqrt (((i.sqrt+1)^3)/2^60))

theorem le_states : w ≤ states k ↔ 2^60*w^4 ≤ y^3 := by
  rw [states,Nat.le_sqrt,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide : 0 < 2^60)]
  rw [show w*w*(w*w)*2^60 = 2^60*w^4 by ring]

theorem grows : Tendsto states atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop ((2^60*b^4)*(2^60*b^4))] with i hi
  exact (le_states i).mpr (((Nat.le_sqrt.mpr hi).trans (Nat.le_succ _)).trans
    (Nat.le_self_pow (by decide) _))

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Stream (states i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply security hl P d hd
  filter_upwards [h,ready,grows.eventually (eventually_ge_atTop 1)] with i hi hr hw
  exact ⟨states i,sufficient i hr hw ((le_states i).mp le_rfl),hi⟩

theorem fixed (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (b : ℕ) (hb : 0 < b)
    (h : ∀ᶠ i in atTop, ∀ X, Stream b (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply security hl P d hd
  filter_upwards [h,ready,grows.eventually (eventually_ge_atTop b)] with i hi hr hw
  exact ⟨b,sufficient i hr hb ((le_states i).mp hw),hi⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshStream
