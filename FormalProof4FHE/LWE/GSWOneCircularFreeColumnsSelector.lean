import FormalProof4FHE.LWE.GSWOneCircularFreeColumnsDither

/-! # A fresh partial comparison with secret events -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreeColumns
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

open ErasedRows (Off adv)
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

/-! ## Comparing an arbitrary set of secrets on the retained columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Y" => Affine.Body k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "SetC" => Finset (Fin (count k))
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "budget" a:arg => Real.sqrt (2 * ((2:ℝ)^scale k)^a / (2:ℝ)^dimension k)

theorem as_partial (I : SetC) (V : phaseOf) (F : Raw) :
    (𝔼 s, trial k I s (V s) F) = partialScore (fresh k) V F I := by
  rw [Sketch.Rectangle.partial_formula]
  rfl

theorem ordinary (hk : 1 ≤ k) (I : SetC) (V : phaseOf) (F : Raw) :
    |(𝔼 s, trial k I s (V s) F) - 𝔼 s, trial k I s 0 F| ≤ budget I.card := by
  rw [as_partial,as_partial k I (fun _ ↦ 0) F]
  unfold partialScore
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun x _ ↦ Sketch.Noisy.fresh_gap hk I V F (fun _ ↦ x))

theorem two (hk : 1 ≤ k) (I : SetC) (V U : phaseOf) (F : Raw)
    (P : (Ks) → Prop) :
    |𝔼 s : Ks, if P s then trial k I s (V s) F - trial k I s (U s) F else 0| ≤
      2 * budget I.card := by
  let V' s := if P s then V s else 0
  let U' s := if P s then U s else 0
  have he (s : Ks) : (if P s then trial k I s (V s) F - trial k I s (U s) F else 0) =
      trial k I s (V' s) F - trial k I s (U' s) F := by
    by_cases h : P s <;> simp [V',U',h]
  simp only [he,Finset.expect_sub_distrib]
  rw [two_mul]
  have ha := ordinary k hk I V' F
  have hb := ordinary k hk I U' F
  rw [abs_sub_comm] at hb
  exact (abs_sub_le _ _ _).trans (add_le_add ha hb)

theorem to_ideal (hk : 1 ≤ k) (I : SetC) (V : phaseOf) (F : Raw) (P : (Ks) → Prop) :
    |𝔼 s : Ks, if P s then trial k I s (V s) F - idealScore F else 0| ≤
      2 * budget I.card := by
  let g (s : Ks) (u : Y) := if P s then trial k I s (V s) F - trial k I s u F else 0
  have he (s : Ks) :
      (if P s then trial k I s (V s) F - idealScore F else 0) = 𝔼 u, g s u := by
    by_cases h : P s
    · simp only [h,g,ite_true,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
        middle]
    simp [g,h]
  simp only [he]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun u _ ↦ two k hk I V (fun _ ↦ u) F P)

theorem selector (hk : 1 ≤ k) (I : SetC) (V : phaseOf) (F : Raw) (P : (Ks) → Prop) :
    |𝔼 s : Ks, if P s then retained k I s (V s) F - idealScore F else 0| ≤
      2 * budget I.card := by
  let g (s : Ks) (u : Y) := if P s then trial k I s (V s + low k u) F - idealScore F else 0
  have he (s : Ks) :
      (if P s then retained k I s (V s) F - idealScore F else 0) = 𝔼 u, g s u := by
    by_cases h : P s <;> simp [g,h,retained,Finset.expect_sub_distrib]
  simp only [he]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun u _ ↦ to_ideal k hk I (fun s ↦ V s + low k u) F P)

end

/-! ## Summing disjoint events and charging conditional failures -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Y" => Affine.Body k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept

local notation "SetC" => Finset (Fin (count k))

variable {J : Type} [Fintype J]
local notation "bad" => J → Bits (dimension k) → Prop
local notation "tests" => J → HelperEntropy.Observation k → ProbComp Bool

theorem run_sum (s : Ks) (v : Y) (F : Raw) (G : tests)
    (h : ∀ X : Obs, (∑ j, ac (G j) X) ≤ ac F X) :
    (∑ j, run (fresh k) s (0,v) (G j)) ≤ run (fresh k) s (0,v) F := by
  simp only [formula,expectation]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [IntervalBits.mass,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun _ _ ↦ h _

theorem disjoint (s : Ks) (v : Y) (F : Raw) (G : tests) (I : J → SetC)
    (hf : ∀ j, Flat k (I j) s (ac (G j))) (h : ∀ X : Obs, (∑ j, ac (G j) X) ≤ ac F X) :
    (∑ j, retained k (I j) s v (G j)) ≤ run (fresh k) s (0,v) F + penalty k := by
  refine le_trans ?_ (sub_le_iff_le_add'.mp (le_trans (le_abs_self _)
    (close k s v F)))
  have he (j : J) := (equals k (I j) s v (G j) (hf j)).symm
  simp only [he,changed,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun _ _ ↦ run_sum k s _ F G h

theorem trial_sum (I : SetC) (s : Ks) (v : Y) (F : Raw) (G : tests)
    (h : ∀ X : Obs, ac F X ≤ ∑ j, ac (G j) X) :
    trial k I s v F ≤ ∑ j, trial k I s v (G j) := by
  simp only [trial,expectation]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [Sketch.Rectangle.observe,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦ h _

theorem paid (I : SetC) (s : Ks) (v : Y) (F G : Raw) (P : bad) (H : tests)
    (h : ∀ X : Obs, ac F X ≤ ac G X + ∑ j, if P j s then ac (H j) X else 0) :
    retained k I s v F ≤ retained k I s v G +
      ∑ j, if P j s then retained k I s v (H j) else 0 := by
  let A : Option J → Raw := fun j ↦ match j with
    | none => G
    | some i => if P i s then H i else (fun _ ↦ pure false)
  have ha (i : J) (X : Obs) : ac (A (some i)) X = if P i s then ac (H i) X else 0 := by
    by_cases hh : P i s <;> simp [A,hh,NativeParity.accept]
  have hb (X : Obs) : ac F X ≤ ∑ j, ac (A j) X := by
    rw [Fintype.sum_option]
    simpa only [ha] using h X
  have hc (i : J) : retained k I s v (A (some i)) =
      if P i s then retained k I s v (H i) else 0 := by
    by_cases hh : P i s
    · simp [hh,A]
    simp [A,hh,retained,trial,Sketch.Rectangle.observe,rawResponse,Sketch.accept,expectation_const]
  have ht : retained k I s v F ≤ ∑ j, retained k I s v (A j) := by
    simp only [retained,← Finset.expect_sum_comm]
    exact Finset.expect_le_expect fun _ _ ↦ trial_sum k I s _ F A hb
  rw [Fintype.sum_option] at ht
  simpa only [hc] using ht

end

end FormalProof4FHE.LWE.GSWOneCircular.FreeColumns
