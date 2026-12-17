import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstUniform

/-! # Equivalence with a single hard secret for each candidate family -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

open Filter
open scoped Topology

def HardSecret : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ∃ a : ∀ j, Secret j, negligible (fun j ↦ ENNReal.ofReal (score j (F j) (a j)))

theorem wins_pos : 0 ≤ wins k f := by
  rw [mean_score,← expectation_const blind (0:ℝ)]
  exact Span.mono_E _ fun t ↦ (bounds k f t).1

theorem hard_of_oneWay (h : OneWay) : HardSecret := by
  intro B F hf
  choose a _ ha using fun j ↦ Finset.exists_min_image Finset.univ (score j (F j))
    Finset.univ_nonempty
  refine ⟨a,negligible_of_le ?_ (h B F hf)⟩
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [mean_score]
  conv_lhs => rw [← expectation_const ($ᵗ Secret j) (score _ _ _)]
  exact Span.mono_E _ fun t ↦ ha j t (Finset.mem_univ _)

theorem oneWay_of_hard (h : HardSecret) : OneWay := by
  intro B F hf
  rw [negligible_ofReal_iff (fun j ↦ wins_pos j (F j))]
  intro d
  let p : Polynomial ℕ := (Polynomial.X+1)^(d+1)
  have hp (j) : 0 < p.eval j := by simp [p]
  choose G hg hu using fun j ↦ uniform j (F j) B p (hf j) (hp j)
  obtain ⟨a,ha⟩ := h (costPoly B p) G hg
  have ht := (negligible_ofReal_iff
    (fun j ↦ add_nonneg (bounds j (G j) (a j)).1 (positive j))).mp
      (negligible_ofReal_add ha error_small) d
  have hv : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hv
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity)
    (wins_pos j _)) ?_ hj
  filter_upwards [eventually_ge_atTop 3] with j hj'
  refine (mul_le_mul_of_nonneg_left (hu j (a j) hj') (by positivity : (0:ℝ) ≤ (j:ℝ)^d)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  simp only [p,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [pow_succ,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show (j:ℝ) ≤ j+1 by linarith) d) (by positivity)

theorem oneWay_iff : OneWay ↔ HardSecret := ⟨hard_of_oneWay,oneWay_of_hard⟩

theorem binary_iff : Affine.Digits.BinarySearch.Secure ↔ HardSecret :=
  Affine.Digits.BinarySearch.oneWay_iff.symm.trans oneWay_iff

theorem circular_iff (hl : Hard dimension) : Circular ↔ HardSecret :=
  (circular_iff_oneWay hl).trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
