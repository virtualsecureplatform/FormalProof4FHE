import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodTable

/-! # Fresh GSW security from trials on ordinary interval-noise samples -/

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
namespace Mini.Remix.Roll.Wet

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


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem overhead_small : negligible (fun i ↦ ENNReal.ofReal (price ρ (atRoot i))) :=
  negligible_ofReal_add price_small (index_negligible (small_fee ρ))

theorem costs (A : Polynomial ℕ) : ∀ᶠ i in atTop,
    ((A.eval i : ℕ):ℝ)*price ρ (atRoot i) ≤ quota (atRoot i) :=
  within (scaled A (overhead_small ρ)) (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (nonnegative ρ _))

theorem circular_of_interval_trials (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      localTrials i ρ h J (A.eval i)) : Circular := by
  apply circular_of_linear_table hl (gates A (addCost+J)) 2
  filter_upwards [eventually_ge_atTop 1,ht,costs ρ A,tail] with i hi hu hc hd
  intro h
  obtain ⟨F,hF,hs⟩ := table i ρ hi h A J (hu h) hc hd
  refine ⟨F,hF,?_⟩
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  linarith only [hs,total_loss i]

theorem circular_of_fresh_trials (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      localTrials i nativeFlood h J (A.eval i)) : Circular :=
  circular_of_interval_trials nativeFlood hl A J ht

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
