import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanBudget

/-! # Public density and one average error bound suffice for the original fresh game -/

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
namespace Mini.Remix.Roll.Wet.Public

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


open Tangent (gate)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
local notation "doubleBatch" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension l
local notation "halves" => splitEquiv R n (count l) (count l)


def dense (h : Room) (J : Polynomial ℕ) (a : ℕ) :=
  ∀ j, live k l j → ∃ f : Trial k l, Cheap k f (J.eval k) ∧
    1 ≤ (a:ℝ)*uniformRate f.accept ∧
    mistake k ρ h j f ≤ uniformRate f.accept * quota l / 4

theorem circular_of_interval_density (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      dense i ρ h J (A.eval i)) : Circular := by
  apply circular_of_interval_trials ρ hl (2*A) J
  filter_upwards [ht,budget ρ hl (2*A) J] with i hi hh
  obtain ⟨δ,hb,hd⟩ := hh
  intro h j hj
  obtain ⟨f,hf,ha,hm⟩ := hi h j hj
  let p := uniformRate f.accept / 2
  have hn : 0 ≤ uniformRate f.accept := ENNReal.toReal_nonneg
  have hu : uniformRate f.accept ≤ 1 := by
    simpa only [uniformRate,Extrapolate.score,ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | ($ᵗ Batch (atRoot i)) >>= testBit f.accept] ≤ 1 from probOutput_le_one)
  have hp : 1 ≤ (((2*A).eval i : ℕ):ℝ)*p := by
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    unfold p
    linarith only [ha]
  refine ⟨f,p,hf,by unfold p; positivity,by unfold p; linarith only [hu],hp,?_⟩
  refine (charge_bound i ρ h j f _ hp (by unfold p; linarith) hf hb).trans ?_
  have he := hd p hp
  unfold p at *
  linarith only [he,hm]

theorem circular_of_density (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      dense i nativeFlood h J (A.eval i)) : Circular :=
  circular_of_interval_density nativeFlood hl A J ht

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
