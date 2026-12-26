import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSecurity

/-! # An inverse polynomial recovery guarantee simultaneously at every secret -/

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
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled eventually_small frequently_large largeWin tolerance)

def Universal : Prop :=
  ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j) (d : ℕ),
    (∀ j, Fits j (F j) (B.eval j)) ∧
      ∃ᶠ j : ℕ in atTop, ∀ t, 1 < ((j:ℝ)+1)^d * score j (F j) t

attribute [local irreducible] score

theorem failure_of_universal (h : Universal) : ¬OneWay := by
  rintro ho
  obtain ⟨B,F,d,hf,hu⟩ := h
  obtain ⟨a,ha⟩ := hard_of_oneWay ho B F hf
  obtain ⟨j,hj,ht⟩ := (hu.and_eventually
    (eventually_small (scaled ((Polynomial.X+1)^d) ha))).exists
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] at ht
  exact ht.not_ge (hj (a j)).le

theorem universal_of_failure (h : ¬OneWay) : Universal := by
  unfold OneWay at h
  push Not at h
  obtain ⟨B,F,hf,hn⟩ := h
  obtain ⟨d,hd⟩ := frequently_large F hn
  let p : Polynomial ℕ := (Polynomial.X+1)^d
  have hp (j) : 0 < p.eval j := by simp [p]
  choose G hg hu using fun j ↦ uniform j (F j) B p (hf j) (hp j)
  refine ⟨costPoly B p,G,d,hg,?_⟩
  apply (hd.and_eventually ((eventually_ge_atTop 3).and
    (eventually_small (scaled p error_small)))).mono
  rintro j ⟨hj,hk,he⟩ t
  have ha := hu j t hk
  simp only [p,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] at he ha
  have hq : 0 < ((j:ℝ)+1)^d := by positivity
  have hv := mul_lt_mul_of_pos_left hj hq
  unfold Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.tolerance at hv
  rw [mul_left_comm,mul_div_cancel₀ _ hq.ne'] at hv
  have ht := mul_le_mul_of_nonneg_left ha hq.le
  rw [mul_add,mul_add,mul_inv_cancel₀ hq.ne'] at ht
  have hm : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  linarith

theorem failure_iff : ¬OneWay ↔ Universal :=
  ⟨universal_of_failure,failure_of_universal⟩

theorem binary_failure_iff : ¬Affine.Digits.BinarySearch.Secure ↔ Universal :=
  Affine.Digits.BinarySearch.oneWay_iff.symm.not.trans failure_iff

theorem circular_failure_iff (hl : Hard dimension) : ¬Circular ↔ Universal :=
  (circular_iff_oneWay hl).not.trans failure_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
