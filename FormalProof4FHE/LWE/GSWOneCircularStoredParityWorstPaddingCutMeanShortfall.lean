import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanShift

/-! # From acceptance on uniform strings to acceptance on secret-dependent bodies -/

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


noncomputable def spread (f : Batch l → Bool) (s : Secret l) :=
  expectation wide (fun u ↦ (fixedRate (f ∘ shift u) s - uniformRate f)^2)

theorem spread_bound (h : Room) {f : Batch l → Bool} {b : ℕ} (hf : Builds raw {f} b)
    {δ : ℝ} (hb : Bound l (addCost.eval k+b) δ) :
    (𝔼 s, spread ρ f s) ≤ 3*δ := by
  have ht (u : Err) := moment (translate k h u hf) hb
  have hh := Span.mono_E wide ht
  simpa only [spread,exchange,uniform_shift,expectation_const] using hh

theorem shortfall (f : Batch l → Bool) (s : Secret l) {p : ℝ} (a : ℕ)
    (ha : 1 ≤ (a:ℝ)*p) (hp : 2*p ≤ uniformRate f) :
    p - rate ρ s (fun X ↦ f X = true) ≤ (a:ℝ)*spread ρ f s + fee ρ l := by
  have ht (u : Err) : p - fixedRate (f ∘ shift u) s ≤
      (a:ℝ)*(fixedRate (f ∘ shift u) s - uniformRate f)^2 := by
    let x := fixedRate (f ∘ shift u) s
    have hn : 0 ≤ x := ENNReal.toReal_nonneg
    change p-x ≤ (a:ℝ)*(x-uniformRate f)^2
    by_cases hx : x ≤ p
    · have he : p ≤ uniformRate f - x := by linarith
      have hs : p ≤ (a:ℝ)*p^2 := by nlinarith [mul_le_mul_of_nonneg_right ha (hn.trans hx)]
      rw [← neg_sq,neg_sub]
      refine (sub_le_self _ hn).trans (hs.trans ?_)
      have := hn.trans hx
      gcongr
    exact (sub_nonpos.mpr (le_of_not_ge hx)).trans (by positivity)
  have hm := Span.mono_E wide ht
  rw [SquaredBias.expectation_sub,expectation_const,expectation_const_mul] at hm
  unfold spread
  linarith only [hm,noisy ρ f s]

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
