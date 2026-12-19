module
public import FormalProof4FHE.TFHE.PBSLayerRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
  (os : List Op)

theorem circuit :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤
      (1/2^44 + 1/2^630 + (n+1:ℕ) * (1/2^80) + os.length * (81/2^51)) +
      (stockLaw rows (n+1)).real {v | openGate bits t v os} := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have h : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [h.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hi : μ.real {w | Aggregate.wideInput w.2.1} ≤ (n+1:ℕ) * (1/2^80) := by
    have h : HasLaw (fun w : Batch (n+1) => w.2.1) (inputLaw rows (n+1)) μ :=
      (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    rw [h.measureReal_eq (p := Aggregate.wideInput) ((Set.to_countable _).measurableSet)]
    exact Aggregate.wideInput_bound rows _
  have hu := (measureReal_union_le _ _).trans (add_le_add hk hi)
  have hc := (measureReal_union_le _ _).trans (add_le_add hu (risk_bound bits rows t os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hc (le_refl _)))
  intro v hv
  by_cases ho : openGate bits t v os
  · exact Or.inr ho
  by_cases he : exceptional v.1
  · exact Or.inl (Or.inl (Or.inl he))
  by_cases hl : Aggregate.wideInput v.2.1
  · exact Or.inl (Or.inl (Or.inr hl))
  exact Or.inl (Or.inr ⟨he,hl,hv,ho⟩)

theorem no_open (h : twoLayers os) (v : Batch (n+1)) : ¬ openGate bits t v os := by
  induction os with
  | nil => exact not_false
  | cons o os ih =>
    rw [twoLayers] at h
    rw [openGate]
    exact not_or.mpr ⟨ih h.1,fun he => he.1 h.2⟩

/-- All input and output registers, under one shared evaluation key.
The depth check allows arbitrary fan-out, aliasing and reconvergence. -/
theorem two_layers (h : twoLayers os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤
      1/2^44 + 1/2^630 + (n+1:ℕ) * (1/2^80) + os.length * (81/2^51) := by
  have he : {v | openGate bits t v os} = ∅ := Set.eq_empty_of_forall_notMem (no_open bits t os h)
  simpa only [he,measureReal_empty,add_zero] using circuit bits rows t os

set_option exponentiation.threshold 1024 in
theorem counted (h : twoLayers os) (hi : n+1 ≤ 2 * os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤
      (65 + 41*(os.length:ℝ))/2^50 := by
  have hh : (1:ℝ)/2^630 ≤ 1/2^50 := by gcongr <;> norm_num
  have ht : ((n+1:ℕ):ℝ) ≤ 2 * (os.length:ℝ) := by exact_mod_cast hi
  exact (two_layers bits rows t os h).trans (by linarith [Nat.cast_nonneg (α := ℝ) os.length])

theorem joint43 (h : twoLayers os) (hi : n+1 ≤ 2 * os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤
      os.length * (1/2^43) := by
  have hg : (1:ℝ) ≤ os.length := by exact_mod_cast (by omega : 1 ≤ os.length)
  exact (counted bits rows t os h hi).trans (by linarith [Nat.cast_nonneg (α := ℝ) os.length])

theorem joint40 (h : twoLayers os) (hi : n+1 ≤ 2 * os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤
      os.length * (1/2^40) :=
  (joint43 bits rows t os h hi).trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

theorem twenty_three (h : twoLayers os) (hi : n+1 ≤ 2 * os.length) (hg : os.length ≤ 23) :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤ 1/2^40 := by
  have ht : (os.length:ℝ) ≤ 23 := by exact_mod_cast hg
  exact (counted bits rows t os h hi).trans (by linarith [Nat.cast_nonneg (α := ℝ) os.length])

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
