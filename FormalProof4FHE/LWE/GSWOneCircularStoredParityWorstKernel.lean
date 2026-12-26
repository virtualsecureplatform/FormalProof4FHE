import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFrequent

/-! # Conditional normalized kernel search with all same-key information -/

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

open Correction.Affine.Rigidity.Public
open Filter
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled eventually_small)

noncomputable def kernel :=
  expectation (fixedKey (fresh k) s) fun x ↦
    if ∃ e : Fin (Rows.rows k) → R, Rows.narrowBox (wideRadius k) e ∧
        Rows.augmented k x *ᵥ Rows.witness k (f (save x)) e = 0 then (1:ℝ) else 0

set_option maxHeartbeats 600000 in
theorem compare (hk : 3 ≤ k) :
    score k f s ≤ kernel k f s ∧ kernel k f s ≤ score k f s + (1/2:ℝ)^k := by
  unfold kernel score chance
  rw [← RandomCheck.indicator,expectation_map]
  simp_rw [← Rows.normalized]
  constructor
  · unfold expectation
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ support (fixedKey (fresh k) s)
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      dsimp only
      by_cases hi : f (save x) = s
      · simp [hi,passes_prefix k s x (valid k s x hx)]
      rw [ite_eq_right hi]
      split <;> norm_num
    simp [probOutput_eq_zero_of_not_mem_support hx]
  refine le_trans ?_ (add_le_add le_rfl (conditional_cost k s hk))
  rw [← expectation_add]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (fixedKey (fresh k) s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    have hn := Rows.cost_nonneg k (s,x)
    by_cases he : f (save x) = s
    · rw [ite_eq_left he]
      split <;> linarith
    rw [ite_eq_right he,zero_add]
    split
    next h => exact Rows.separated k x s (f (save x)) (passes_prefix k s x (valid k s x hx)) h (Ne.symm he)
    exact hn
  simp [probOutput_eq_zero_of_not_mem_support hx]

def KernelUniversal : Prop :=
  ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j) (d : ℕ),
    (∀ j, Fits j (F j) (B.eval j)) ∧
      ∃ᶠ j : ℕ in atTop, ∀ t, 1 < ((j:ℝ)+1)^d * kernel j (F j) t

attribute [local irreducible] score kernel

theorem kernel_iff : ¬OneWay ↔ KernelUniversal := by
  constructor
  · intro h
    obtain ⟨B,F,d,hf,hu⟩ := universal_of_failure h
    refine ⟨B,F,d,hf,?_⟩
    apply (hu.and_eventually (eventually_ge_atTop 3)).mono
    rintro j ⟨hj,hk⟩ t
    exact (hj t).trans_le (mul_le_mul_of_nonneg_left (compare j (F j) t hk).1 (by positivity))
  rintro ⟨B,F,d,hf,hu⟩ ho
  obtain ⟨a,ha⟩ := hard_of_oneWay ho B F hf
  have ht := eventually_small (scaled ((Polynomial.X+1)^d)
    (negligible_ofReal_add ha DiscreteGaussianTail.half_pow_negligible))
  obtain ⟨j,hj,hk,hb⟩ := (hu.and_eventually ((eventually_ge_atTop 3).and ht)).exists
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hb
  exact hb.not_ge ((hj (a j)).le.trans (mul_le_mul_of_nonneg_left
    (compare j (F j) (a j) hk).2 (by positivity)))

theorem circular_kernel (hl : Hard dimension) : ¬Circular ↔ KernelUniversal :=
  (circular_iff_oneWay hl).not.trans kernel_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
