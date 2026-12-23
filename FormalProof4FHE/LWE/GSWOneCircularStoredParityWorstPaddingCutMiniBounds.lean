import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniFamily

/-! # Subcubic dimension and an explicit exponential radius -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini

variable {l m : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


theorem subcubic (c : ℕ) : ∀ᶠ i in atTop, c * dimension (indexAt i) ≤ (i+1)^3 := by
  filter_upwards [base_tends.eventually (eventually_ge_atTop (c*64*4096^3)),
    eventually_ge_atTop 1] with i hb hi
  have hp : 0 < indexAt i := by
    unfold indexAt
    have := base_floor i
    positivity
  rw [dim_formula]
  have he : indexAt i + 1 ≤ 2*indexAt i := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4096^3)
  calc
    _ ≤ 4096^3 * (c * (2*(2*indexAt i)^5)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)))
    _ = (c*64*4096^3)*(base i)^35 := by unfold indexAt; ring
    _ ≤ base i * (base i)^35 := Nat.mul_le_mul_right _ hb
    _ = ((base i)^12)^3 := by rw [← pow_succ',← pow_mul]
    _ ≤ (4096*(i+1))^3 := Nat.pow_le_pow_left
      ((base_upper i hi).trans (Nat.mul_le_mul_left _ (Nat.le_succ i))) _
    _ = _ := mul_pow _ _ _

def tolerance (i : ℕ) := 2^(i-Nat.sqrt i)

theorem tolerance_le (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, tolerance i ≤ exponentialRadius P i := by
  filter_upwards [root_dominates (P+1)] with i hi
  rw [Polynomial.eval_add,Polynomial.eval_one] at hi
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  refine (Nat.mul_le_mul_left (tolerance i) hi).trans ?_
  rw [tolerance,rootRadius,← pow_add,Nat.sub_add_cancel (Nat.sqrt_le_self i)]

theorem success_mono (h : LayoutFit k l m) (F : Batch l → System k) {a b : ℕ} (hab : a ≤ b) :
    success k h F a ≤ success k h F b := by
  apply Span.mono_E
  intro x
  split
  · rename_i hx
    have ht : covers k h x.1 (F x.2) b :=
      fun j hj ↦ (hx j hj).trans hab
    rw [ite_eq_left ht]
  split <;> norm_num

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
