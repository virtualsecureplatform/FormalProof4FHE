import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniGates

/-! # Transferring the probability of supplying the smaller product table -/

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
namespace Mini

variable {l m : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


open IntervalCover.Circuit.Gates.Decode (unpack)

noncomputable def success (h : LayoutFit k l m) (F : Batch l → System k) (b : ℕ) :=
  expectation draw (fun x ↦ if covers k h x.1 (F x.2) b then (1:ℝ) else 0)

noncomputable def charge (h : Fit k l) (C : Tbl) (g : ShortSolver k) (b : ℕ) (X : Batch l) :=
  if succeeds k g b (masks k h C X.1) then (0:ℝ) else 1

theorem charge_choice (h : Fit k l) (g : ShortSolver k) (b : ℕ) :
    ∃ C, expectation draw (fun x ↦ charge k h C g b x.2) ≤ shortRisk k g b := by
  let F := fun A ↦ if succeeds k g b A then (0:ℝ) else 1
  obtain ⟨C,_,hc⟩ := Finset.exists_min_image Finset.univ
    (fun C ↦ 𝔼 A, F (masks k h C A)) Finset.univ_nonempty
  refine ⟨C,?_⟩
  simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,charge]
  have ht (A : Pad l) := expectation_const (ProbComp.sampleIID (count l) (narrow l))
    (if succeeds k g b (masks k h C A) then (0:ℝ) else 1)
  simp_rw [ht]
  rw [expectation_const,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact (Finset.le_expect Finset.univ_nonempty hc).trans (combine_uniform k h F).le

theorem success_bound (h : Fit k l) (g : ShortSolver k) (b t : ℕ)
    (hb : b+N+1 ≤ t) (he : narrowPrecision l ≤ t) :
    ∃ C, ∀ F : Batch l → System k,
      success k h F b ≤ ordinary l (recover k h C F g) + shortRisk k g t := by
  obtain ⟨C,hc⟩ := charge_choice k h g t
  refine ⟨C,fun F ↦ le_trans ?_ (add_le_add le_rfl hc)⟩
  rw [ordinary,Plain.score,success,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  rintro ⟨s,X⟩ _
  by_cases hy : (s,X) ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff,Prod.mk.injEq] at hy
    obtain ⟨s₁,_,A,_,e,hx,rfl,rfl⟩ := hy
    simp only [charge,unpack,readView_storeTranscript]
    by_cases hg : succeeds k g t (masks k h C A)
    · rw [ite_eq_left hg,add_zero]
      split
      · next hf =>
          rw [recover_eq k h C F g b t hb he s A e hx hg hf]
          simp
      exact ENNReal.toReal_nonneg
    rw [ite_eq_right hg]
    split
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    positivity
  simp [probOutput_eq_zero_of_not_mem_support hy]

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
