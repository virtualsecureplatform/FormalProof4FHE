import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeFix

/-! # Fresh GSW security from one random product coefficient -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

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


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem missed_small (A : Polynomial ℕ) : ∀ᶠ i in atTop,
    ((A.eval i:ℕ):ℝ)*(((width i - cutoff i:ℕ):ℝ)*(1/2:ℝ)^i) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1,eventually_small
    (scaled (A*(2*(Polynomial.X+1))) DiscreteGaussianTail.half_pow_negligible)]
    with i hi hu
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,mul_assoc] at hu
  rw [Disclosure.Selective.Counts.high_width i hi,scale]
  exact hu.le

def ready (ρ : Flood) (h : Room) (m a b : ℕ) :=
  1 ≤ m ∧ ∃ (i : {j : Edge k // live k l j}) (f : Family) (C : Offset),
    (∀ X, Cheap k (trial k m k f X) b) ∧
    2 ≤ (a:ℝ)*score k ρ h i.val m k f C

theorem circular_of_slopes (ρ : Flood) (hl : Hard dimension) (M A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      ready i ρ h (M.eval i) (A.eval i) (J.eval i)) : Circular := by
  apply circular_of_interval_density ρ hl A J
  filter_upwards [eventually_ge_atTop 1,ht,budget M,missed_small A] with t hk hu hc he
  intro h j hj
  obtain ⟨hm,i,f,C,hf,ha⟩ := hu h
  obtain ⟨X,hx,hb⟩ := fix_starts t ρ hk h i.val (M.eval t) t hm hc f C (A.eval t)
    (by linarith only [he,ha])
  let v : {j : Edge t // live t (atRoot t) j} := ⟨j,hj⟩
  refine ⟨_,Rounded.Adaptive.cheap t h (Rounded.Adaptive.move t i v) (hf X),?_,?_⟩
  · rw [Rounded.Adaptive.density]
    exact hx
  rw [Rounded.Adaptive.density,show j = v.val by rfl,Rounded.Adaptive.mistake_eq]
  exact hb

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
