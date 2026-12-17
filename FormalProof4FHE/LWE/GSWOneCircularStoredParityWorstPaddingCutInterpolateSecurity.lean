import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutInterpolateJoint

/-! # Fresh circular security from interpolation at two planted secrets -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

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

open Rounded.Adaptive (reroute move)

local notation "Event" => Secret l → (Err) → Secret l → (Err) → Pad l → ℝ

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def interpolates (h : Room) (a : ℕ) :=
  ∃ (i : Active) (F : TrialRow), Fast k F a ∧
    avg ρ (lowerError k h i F) + avg ρ (upperError k h i F) ≤ quota l / 4

theorem circular_of_interpolation (hl : Hard dimension) (J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      interpolates i ρ h (J.eval i)) : Circular := by
  obtain ⟨ε,hn,hd,hb⟩ := hybrid ρ hl (Interpolation.price J)
  apply circular_of_interval_density ρ hl 1 J
  filter_upwards [eventually_ge_atTop 1,ht,within (scaled 8 hd)
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hn i))] with t ht' hu he
  intro h j hj
  obtain ⟨i,F,hf,ha⟩ := hu h
  let v : {j : Edge t // live t (atRoot t) j} := ⟨j,hj⟩
  have hh : uniformRate (always t F).accept = 1 := unitScore _
  refine ⟨reroute t h (move t i v) (always t F),
    Rounded.Adaptive.cheap t h _ (cheap t hf),?_,?_⟩
  · rw [Rounded.Adaptive.density,hh,Polynomial.eval_one]
    norm_num
  rw [show j = v.val from rfl,Rounded.Adaptive.mistake_eq,Rounded.Adaptive.density,hh,one_mul]
  have hm := bridge t ρ ht' h i hf (hb t h)
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat] at he
  rw [← mean_errors] at ha
  linarith only [ha,he,hm]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
