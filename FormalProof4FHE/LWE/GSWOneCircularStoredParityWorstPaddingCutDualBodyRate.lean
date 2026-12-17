import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyTest

/-! # An inverse-polynomial criterion for two genuine noisy bodies -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

def predicts (h : Room) (a b : ℕ) :=
  ∃ (i : Active) (F : Plans), (∀ x, Cheap k (F x) b) ∧
    complementary k h (left k l i) F ∧
    1 ≤ (a:ℝ)*density k (left k l i) F ∧
    4*(a:ℝ)*Form.factor k l (2*a)*risk k ρ h (left k l i) F ≤ 1

theorem circular_of_two_bodies (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      predicts i ρ h (A.eval i) (J.eval i)) : Circular := by
  obtain ⟨ε,hn,hd,hb⟩ := hybrid ρ hl (Dual.price J)
  apply Gates.circular_of_average ρ hl (2*A) (Sharing.price J)
  filter_upwards [eventually_ge_atTop 1,ht,Gates.fee_bound A
    (δ := fun i ↦ ε i + ε i) (fun i ↦ add_nonneg (hn i) (hn i))
    (negligible_ofReal_add hd hd)] with t ht' hu he
  intro h
  obtain ⟨i,F,hf,hc,ha,hr⟩ := hu h
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
  refine Sharing.choose_line t ht' ρ h _ J i F hf ?_
  have hh : 0 < dimension (atRoot t) := by rw [dim_formula]; positivity
  rw [quota,le_div_iff₀ (by positivity)] at he
  rw [density_eq,risk_eq t ρ h _ F hc,Nat.cast_mul,Nat.cast_ofNat]
  have hm := mul_le_mul_of_nonneg_left (transfer t ρ ht' h (left t (atRoot t) i) F hf (hb t h))
    (show 0 ≤ 2*((A.eval t:ℕ):ℝ)*Form.factor t (atRoot t) (2*A.eval t) by
      unfold Form.factor queries; positivity)
  unfold Form.factor at hm hr ⊢
  linarith only [he,hm,ha,hr]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
