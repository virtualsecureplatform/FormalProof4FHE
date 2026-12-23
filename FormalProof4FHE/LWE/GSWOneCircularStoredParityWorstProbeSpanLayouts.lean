import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanUncovered

/-! # Averaging over layouts and orientation plans -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))
open Filter

variable {ι : Type} [Fintype ι] (layouts : ι → Order r k) (plans : ι → Plan k)

noncomputable def fraction (a : ℕ) (x : Sample k) : ℝ :=
  𝔼 j : ι, if covered k (layouts j) (plans j) f a x then (1:ℝ) else 0

noncomputable def frequent (a b : ℕ) := expectation (source k) fun x ↦
  if 1 ≤ (b:ℝ) * fraction k f layouts plans a x then (1:ℝ) else 0

theorem best_layout [Nonempty ι] (a b : ℕ) :
    ∃ j : ι, frequent k f layouts plans a b ≤
      (b:ℝ) * coverage k (layouts j) (plans j) f a := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ coverage k (layouts j) (plans j) f a) Finset.univ_nonempty
  refine ⟨j,?_⟩
  have h : expectation (source k) (fraction k f layouts plans a) =
      𝔼 i : ι, coverage k (layouts i) (plans i) f a := by
    simp only [coverage,fraction,expectation,← Finset.mul_expect,Finset.expect_sum_comm]
  have hm := Finset.expect_le Finset.univ_nonempty hj
  rw [← h] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b))
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro x
  split
  · assumption
  apply mul_nonneg (Nat.cast_nonneg b)
  exact Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num

variable {dim : ℕ → ℕ} {ιs : ℕ → Type} [∀ i, Fintype (ιs i)] [∀ i, Nonempty (ιs i)]
  (E : ∀ i, ιs i → Order (dim i) i) (U : ∀ i, ιs i → Plan i)

theorem frequent_secure (hl : Hard dim) (hr : ∀ᶠ i in atTop, i ≤ dimension i - dim i)
    (P A T₀ : Polynomial ℕ) (F : ∀ i, Guess i)
    (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (frequent i (F i) (E i) (U i) (A.eval i) (T₀.eval i))) := by
  choose j hj using fun i ↦ best_layout i (F i) (E i) (U i) (A.eval i) (T₀.eval i)
  have h := coverage_secure hl hr (fun i ↦ E i (j i)) (fun i ↦ U i (j i)) P A F hf
  refine negligible_of_le ?_ (negligible_polynomial_mul h T₀)
  intro i
  refine (ENNReal.ofReal_le_ofReal (hj i)).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
