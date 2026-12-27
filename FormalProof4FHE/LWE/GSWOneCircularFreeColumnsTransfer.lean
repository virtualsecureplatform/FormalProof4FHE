import FormalProof4FHE.LWE.GSWOneCircularFreeColumnsSelector

/-! # Combining conditional estimates without repeated noise charges -/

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

/-! ## Paying for fixed tests selected on arbitrary secret events -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "SetC" => Finset (Fin (count k))
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "budget" a:arg => Real.sqrt (2 * ((2:ℝ)^scale k)^a / (2:ℝ)^dimension k)

variable {J : Type} [Fintype J]
local notation "bad" => J → Bits (dimension k) → Prop
local notation "tests" => J → HelperEntropy.Observation k → ProbComp Bool
local notation "chosen" => Bits (dimension k) → HelperEntropy.Observation k → ProbComp Bool

theorem whole (hk : 1 ≤ k) (I : SetC) (V : phaseOf) (F : Raw) :
    idealScore F ≤ (𝔼 s, retained k I s (V s) F) + 2 * budget I.card := by
  have he := (abs_le.mp (selector k hk I V F (fun _ ↦ True))).1
  simp only [ite_true,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at he
  linarith only [he]

theorem event (hk : 1 ≤ k) (I : SetC) (V : phaseOf) (F : Raw) (P : (Ks) → Prop) :
    (𝔼 s, if P s then retained k I s (V s) F else 0) ≤
      (𝔼 X : Obs, 𝔼 s, if P s then ac F X else 0) + 2 * budget I.card := by
  rw [Finset.expect_comm]
  have he (s : Ks) : (𝔼 X : Obs, if P s then ac F X else 0) =
      if P s then idealScore F else 0 := by
    by_cases h : P s <;> simp [h,UniformCover.average]
  simp only [he]
  rw [← sub_le_iff_le_add',← Finset.expect_sub_distrib]
  refine le_trans ?_ (abs_le.mp (selector k hk I V F P)).2
  apply Finset.expect_le_expect
  intro s _
  by_cases h : P s <;> simp [h]

noncomputable def fee (d r : ℕ) := ((r:ℝ) + 1) * (2 * budget d)

theorem fee_sum (x y : ℝ) {a d r : ℕ} (hi : a ≤ d) :
    x + (y + (r:ℝ) * (2 * budget a)) + 2 * budget a ≤ x + y + fee k d r := by
  have hb : budget a ≤ budget d :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hi)
        (by norm_num)) (by positivity))
  unfold fee
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) r)
  linarith only [hb,hc]

theorem pack (hk : 1 ≤ k) (I : SetC) {d : ℕ} (hi : I.card ≤ d) (V : phaseOf)
    (F : Raw) (G : chosen) (P : bad) (H : tests)
    (h : ∀ s (X : Obs), ac F X ≤ ac (G s) X + ∑ j, if P j s then ac (H j) X else 0) :
    idealScore F ≤ (𝔼 s, retained k I s (V s) (G s)) +
      (𝔼 X : Obs, 𝔼 s, ∑ j, if P j s then ac (H j) X else 0) + fee k d (Fintype.card J) := by
  have ht := (whole k hk I V F).trans (add_le_add
    (Finset.expect_le_expect fun s _ ↦ paid k I s (V s) F (G s) P H (h s)) le_rfl)
  rw [Finset.expect_add_distrib,Finset.expect_sum_comm] at ht
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ event k hk I V (H j) (P j)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at he
  simp only [Finset.expect_sum_comm]
  refine ht.trans ((add_le_add (add_le_add le_rfl he) le_rfl).trans ?_)
  exact fee_sum k _ _ hi

end

/-! ## Adding the estimates for the choices of fully visible columns -/

section

variable (k : ℕ)

local notation "Obs" => HelperEntropy.Observation k

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "SetC" => Finset (Fin (count k))
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

variable {J : Type} [Fintype J]
local notation "bad" => J → Bits (dimension k) → Prop
local notation "tests" => J → HelperEntropy.Observation k → ProbComp Bool
local notation "chosen" => Bits (dimension k) → HelperEntropy.Observation k → ProbComp Bool

variable {L : Type} [Fintype L]
local notation "Cost" d:arg => (Fintype.card L : ℝ) * fee k d (Fintype.card J)
local notation "mid" => run (fresh k)

theorem aggregate (I : L → SetC) (V : phaseOf) (G : L → chosen) (F : Raw)
    (hf : ∀ i s, Flat k (I i) s (ac (G i s)))
    (hl : ∀ s (X : Obs), (∑ i, ac (G i s) X) ≤ ac F X) :
    (∑ i, 𝔼 s, retained k (I i) s (V s) (G i s)) ≤
      (𝔼 s, mid s (0,V s) F) + penalty k := by
  rw [← Finset.expect_sum_comm]
  have he := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    disjoint k s (V s) F (fun i ↦ G i s) I (fun i ↦ hf i s) (hl s)
  rwa [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at he

theorem add_all (F : Raw) (T : L → Raw)
    (ht : ∀ X : Obs, ac F X = ∑ i, ac (T i) X) :
    idealScore F = ∑ i, idealScore (T i) := by
  simp only [UniformCover.average,ht,Finset.expect_sum_comm]

theorem combine (hk : 1 ≤ k) (I : L → SetC) {d : ℕ} (hi : ∀ i, (I i).card ≤ d)
    (V : phaseOf) (F : Raw) (T : L → Raw) (G : L → chosen)
    (P : L → bad) (H : L → tests) {ε : ℝ}
    (ht : ∀ X : Obs, ac F X = ∑ i, ac (T i) X)
    (hf : ∀ i s, Flat k (I i) s (ac (G i s)))
    (hl : ∀ s (X : Obs), (∑ i, ac (G i s) X) ≤ ac F X)
    (h : ∀ i s (X : Obs), ac (T i) X ≤ ac (G i s) X +
      ∑ j, if P i j s then ac (H i j) X else 0)
    (he : (𝔼 X : Obs, 𝔼 s, ∑ i, ∑ j, if P i j s then ac (H i j) X else 0) ≤ ε) :
    idealScore F ≤ ((𝔼 s, mid s (0,V s) F) + penalty k) + ε + Cost d := by
  rw [add_all k F T ht]
  refine (Finset.sum_le_sum fun i _ ↦ pack k hk (I i) (hi i) V (T i) (G i) (P i) (H i)
    (h i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  refine add_le_add (add_le_add (aggregate k I V G F hf hl) ?_) le_rfl
  simpa only [Finset.expect_sum_comm] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.FreeColumns
