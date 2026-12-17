import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanMiss

/-! # Sampling and compressing a response without computing its rank -/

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

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

variable (F : B r → B n) (y : B n)

noncomputable def patterns :=
  (Finset.univ.filter fun u : B n ↦ form u y = true).image (fun u x ↦ form u (F x))

def packed (X : Fin t → B r) (C : Fin m → B t) : Fin m → B n :=
  fun j ↦ encode (F ∘ X) (C j)

noncomputable def detected (X : Fin t → B r) (C : Fin m → B t) : ℝ :=
  if member (packed F X C) y then 1 else 0

theorem miss_union (X : Fin t → B r) (C : Fin m → B t) :
    1 - detected F y X C ≤ ∑ q ∈ patterns F y, miss q X C := by
  have hp (q : B r → Bool) (_ : q ∈ patterns F y) : 0 ≤ miss q X C := by
    unfold miss
    split <;> norm_num
  unfold detected
  cases h : member (packed F X C) y
  · obtain ⟨u,hu,hc⟩ := separator _ _ h
    let q := fun x ↦ form u (F x)
    have hq : q ∈ patterns F y :=
      Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩
    have he : ∀ i, form (C i) (q ∘ X) = false := fun i ↦
      (form_encode (F ∘ X) (C i) u).symm.trans (hc i)
    exact (show _ ≤ miss q X C by simp [miss,he]).trans (Finset.single_le_sum hp hq)
  simpa using Finset.sum_nonneg hp

def visible (a m : ℕ) : Prop :=
  4 * (patterns F y).card ≤ 2^m ∧
    ∀ q ∈ patterns F y, 1 ≤ (a:ℝ)*Degree.mass q

theorem compress (a m : ℕ) (hv : visible F y a m) :
    1 ≤ 2 * (𝔼 X : Fin (a*m) → B r, 𝔼 C : Fin m → B (a*m), detected F y X C) := by
  have h := Finset.expect_le_expect (s := Finset.univ) (fun X _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun C _ ↦
      miss_union F y (X : Fin (a*m) → B r) (C : Fin m → B (a*m))))
  simp only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sum_comm] at h
  have he := h.trans (Finset.sum_le_sum fun q hq ↦ miss_average q a m (hv.2 q hq))
  rw [Finset.sum_const,nsmul_eq_mul] at he
  have hc : 4 * ((patterns F y).card : ℝ) ≤ 2^m := by exact_mod_cast hv.1
  have hb : ((patterns F y).card : ℝ) * ((1/2:ℝ)^m+(1/2:ℝ)^m) ≤ 1/2 := by
    rw [div_pow,one_pow]
    field_simp
    linarith
  linarith only [he,hb]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
