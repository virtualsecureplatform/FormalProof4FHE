import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixGates

/-! # Negligible sampling error and sufficient noise tolerance -/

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
namespace Mini.Remix

variable {l : ℕ}
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem index_negligible {f : ℕ → ℝ≥0∞} (hf : negligible f) :
    negligible (fun i ↦ f (atRoot i)) := by
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((hf (2*n)).comp grows) (fun _ ↦ bot_le) ?_
  intro i
  simp only [Function.comp_apply,pow_mul]
  have h : i ≤ atRoot i ^ 2 := by have := square_bound i; omega
  have he : (i : ℝ≥0∞) ≤ (atRoot i : ℝ≥0∞)^2 := by exact_mod_cast h
  gcongr

theorem smaller_search (hl : Hard dimension) (L : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i (g : Batch (atRoot i) → Secret (atRoot i)), efficient (atRoot i) g (L.eval i) →
        ordinary (atRoot i) g ≤ δ i := by
  let B := L.comp (Polynomial.X^2)
  choose G hg hm using fun i ↦ best_ordinary i (B.eval i)
  refine ⟨_,index_negligible (ordinary_secure hl B G hg),?_⟩
  intro i g h
  apply hm _ g
  intro j
  apply (h j).budget
  simp only [B,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  exact poly_mono L (by have := square_bound i; omega)


theorem slack_small : negligible (fun i ↦ ENNReal.ofReal (slackCost i (atRoot i))) := by
  simpa only [slackCost,samples_eval] using
    scaled samplesPoly (index_negligible DiscreteGaussianTail.half_pow_negligible)

theorem noise_budget (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, count (atRoot i) * narrowPrecision (atRoot i) ≤ exponentialRadius P i := by
  filter_upwards [smaller,exponential_dominates P (rowPolynomial * (Polynomial.X+1)^4)]
    with i hi he
  have hh := (poly_mono (rowPolynomial * (Polynomial.X+1)^4) hi).trans he
  rw [Polynomial.eval_mul,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one] at hh
  exact hh

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
