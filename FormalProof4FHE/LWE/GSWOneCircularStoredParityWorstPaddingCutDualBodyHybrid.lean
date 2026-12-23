import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyMoment

/-! # Uniform security for a second independent cleared secret -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def close (l : ℕ) (a : ℕ) (δ : ℝ) :=
  ∀ (o : Fin (dimension l)) (f : Batch l → Bool), Builds (batch (modulus l) (dimension l) (count l) (width l)) {f} a →
    uniformRate f ≤ (𝔼 s, rate ρ (clear o s) (fun Y ↦ f Y = true)) + δ

theorem hybrid (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, LayoutFit i (atRoot i) (publicSamples i) → close ρ (atRoot i) (J.eval i) (ε i) := by
  obtain ⟨δ,hd,hb⟩ := envelope hl J
  refine ⟨fun i ↦ Real.sqrt (6*δ i) + fee ρ (atRoot i),?_,?_,?_⟩
  · intro i
    unfold fee Reduction.loss
    positivity
  · apply negligible_ofReal_add _ (index_negligible (small_fee ρ))
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    have he (i) : (Real.sqrt (6*δ i))^2 = 6*δ i :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (hb i).1)
    simpa only [he,Polynomial.eval_ofNat,Nat.cast_ofNat] using scaled 6 hd
  intro i h o f hf
  exact switch i ρ h o hf (hb i).2

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
