import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdaptiveMenu

/-! # Simultaneous adaptive tests and one guess on the public code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open scoped Classical
open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "I" => publicOnly k
local notation "ε" => (1/2:ℝ)^k
local notation "code" => (fun (C : CType) (s : Secret k) ↦ (binaryEmbed s ᵥ* C))

variable {T : Type} [Fintype T] {r : ℕ} (W : T → Plan k r)
  (t : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) →
    (Fin (size k) → ZMod (modulus k)) → T) (g : T → Secret k)

omit [Fintype T] in
theorem guess_bound (C : CType) :
    (expectation ($ᵗ Secret k) fun s ↦ if s = g (t C (code C s)) then (1:ℝ) else 0) ≤ ε := by
  have hs : Finset.univ.filter (fun s ↦ s = g (t C (code C s))) ⊆
      Finset.univ.image (fun y ↦ g (t C y)) := by
    intro s h
    exact Finset.mem_image.mpr ⟨code C s,Finset.mem_univ _,(Finset.mem_filter.mp h).2.symm⟩
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  refine le_trans ?_ (small_fraction k _ (room k).1)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_univ,hash_card] at hh
  exact_mod_cast hh

noncomputable def fee := ε + M * (3 * ε)

theorem choices (hr : r+k ≤ N) (hm : Menu k W) :
    (expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k) fun s ↦
      if bad k (W (t C (code C s))) s ∨ s = g (t C (code C s)) then (1:ℝ) else 0) ≤ fee k := by
  let f := fun j (C : CType) s ↦ if s ∈ blocked k W j (t C (code C s)) then (1:ℝ) else 0
  let h := fun (C : CType) s ↦ if s = g (t C (code C s)) then (1:ℝ) else 0
  refine le_trans (b := expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k)
    fun s ↦ h C s + ∑ j, f j C s) ?_ ?_
  · apply Span.mono_E
    intro C
    apply Span.mono_E
    intro s
    have hp (j) : 0 ≤ f j C s := by unfold f; split <;> norm_num
    have hh : 0 ≤ h C s := by unfold h; split <;> norm_num
    split
    next hc =>
      rcases hc with ⟨j,hj⟩|hg
      · refine le_trans ?_ ((Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_left hh))
        simp [f,blocked,hj]
      exact le_add_of_le_of_nonneg (by unfold h; rw [ite_eq_left hg]) (Finset.sum_nonneg fun j _ ↦ hp j)
    exact add_nonneg hh (Finset.sum_nonneg fun j _ ↦ hp j)
  simp_rw [expectation_add]
  refine add_le_add ?_ ?_
  · conv_rhs => rw [← expectation_const ($ᵗ CType) ε]
    exact Span.mono_E _ (guess_bound k t g)
  have hs {A : Type} [Fintype A] (P : ProbComp A) (F : Fin M → A → ℝ) :
      (expectation P fun x ↦ ∑ j, F j x) = ∑ j, expectation P (F j) := by
    unfold expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hs]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ blocked_bound k W t hr hm j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
