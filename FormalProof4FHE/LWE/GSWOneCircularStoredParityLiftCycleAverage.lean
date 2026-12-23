import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleDecoder

/-! # Average absolute distinguishing gap at and beyond the fixed horizon -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (O : ∀ j, ViewObserver j) (m : ℕ → ℕ)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)
    (hm : ∀ j, threshold j ≤ m j)

noncomputable def averageBias (t : ℕ) := expectation (path T t) fun z ↦
  |signedBias (cutoff k) (fresh k) (native k) (publicSamples k) (alter k z D)|

theorem bias_bound (p t : ℕ) :
    (averageBias k D t)^2 ≤ (N:ℝ) / 2^(Query.depth p k) +
      4 * 2^(Query.depth p k) * chanceAt k D p t := by
  unfold averageBias chanceAt
  apply (square_mean _ _).trans
  rw [← expectation_const_mul,← expectation_const (path T t)
    ((N:ℝ) / 2^(Query.depth p k)),← expectation_add]
  exact Span.mono_E _ fun z ↦ search_bound (cutoff k) (fresh k) (native k)
    (publicSamples k) (alter k z D) (Query.depth p k)

include hl ho hm in
theorem bias_decay :
    negligible (fun j ↦ ENNReal.ofReal (averageBias j (O j) (m j))) := by
  have ha : negligible (fun j ↦ ENNReal.ofReal (averageBias j (O j) (m j) / 2)) := by
    refine Query.decay (d := dimension) (fun j ↦ le_rfl) _
      (fun p j ↦ chanceAt j (O j) p (m j)) ?_ ?_ ?_ (chance_decay O m hl B ho hm)
    · intro j
      apply div_nonneg _ (by norm_num)
      unfold averageBias expectation
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    · intro p j
      unfold chanceAt chance expectation
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    intro p j
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact bias_bound _ _ _ _
  refine negligible_of_le ?_ (negligible_ofReal_add ha ha)
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith

noncomputable def averageGap (t : ℕ) := expectation (path T t) fun z ↦ |test k D z|

theorem avg_bound (hk : 7 ≤ k) (t : ℕ) :
    averageGap k D t ≤ ((N+1:ℕ):ℝ) * averageBias k D t + overhead M k := by
  unfold averageGap averageBias
  rw [← expectation_const_mul,← expectation_const (path T t) (overhead M k),
    ← expectation_add]
  apply Span.mono_E
  intro z
  rw [← add_zero z,← test_alter,test_zero,key_law]
  simp only [add_zero,Nat.cast_add,Nat.cast_one]
  have ht := StoredParity.identity (cutoff k) (native k) (publicSamples k)
    (alter k z D) (wideRadius k) (retries k) (r := scale k ^ 2)
    (by simp [modulus]) (Overlap.room k hk)
  rw [← abs_of_pos (show 0 < (N+1:ℝ) by positivity),← abs_mul]
  unfold Sketch.accept
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  apply (abs_abs_sub_abs_le _ _).trans
  apply ht.trans
  unfold overhead Reduction.loss
  have h : 2 ^ cutoff k ≤ narrowPrecision k + weight k := Nat.le_add_left _ _
  gcongr

include hl ho hm in
theorem average_secure :
    negligible (fun j ↦ ENNReal.ofReal (averageGap j (O j) (m j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (scaled (size+1) (bias_decay O m hl B ho hm)) native_overhead_negligible)
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact ENNReal.ofReal_le_ofReal (avg_bound j _ hj _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
