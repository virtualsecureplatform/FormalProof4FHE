import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRoundRisk

/-! # A sufficient construction on exact rounded inner products -/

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
namespace Mini.Remix.Roll.Wet.Public.Rounded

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


local notation "r" => radius l
local notation "B" => (radius l * radius l)
local notation "U" => ZMod (radius l * radius l)
attribute [local instance] base


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem rounding_small : negligible (fun i ↦ ENNReal.ofReal (roundingCost (atRoot i))) := by
  apply index_negligible (f := fun i ↦ ENNReal.ofReal (roundingCost i))
  simp only [roundingCost]
  simp_rw [← rowPolynomial_eval]
  apply scaled rowPolynomial
  simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using
    scaled 3 DiscreteGaussianTail.half_pow_negligible

theorem affordable (A : Polynomial ℕ) : ∀ᶠ i in atTop, ∀ a : ℝ,
    1 ≤ ((A.eval i:ℕ):ℝ)*a → roundingCost (atRoot i) ≤ a*quota (atRoot i)/8 := by
  filter_upwards [within (scaled (8*A) rounding_small)
    (by intro i; unfold roundingCost; positivity)] with i hi
  intro a ha
  have hs : 0 < a := by
    by_contra! he
    linarith only [ha,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (A.eval i)) he]
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hi
  have hn : 0 ≤ roundingCost (atRoot i) := by unfold roundingCost; positivity
  linarith only [mul_le_mul_of_nonneg_right ha hn,mul_le_mul_of_nonneg_right hi hs.le]

def trials (h : Room) (J : Polynomial ℕ) (a : ℕ) :=
  ∀ j, live k l j → ∃ f : Trial k l, Cheap k f (J.eval k) ∧ readsLabels k f ∧
    1 ≤ (a:ℝ)*uniformRate f.accept ∧
    exactRisk k h j f ≤ uniformRate f.accept * quota l / 8

theorem circular_of_labels (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      trials i h J (A.eval i)) : Circular := by
  apply circular_of_interval_density smallFlood hl A J
  filter_upwards [ht,affordable A] with i hi hc
  intro h j hj
  obtain ⟨f,hf,hr,ha,he⟩ := hi h j hj
  refine ⟨f,hf,ha,(comparison i (by unfold atRoot; omega) h j f hr).trans ?_⟩
  linarith only [he,hc _ ha]

end Mini.Remix.Roll.Wet.Public.Rounded

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
