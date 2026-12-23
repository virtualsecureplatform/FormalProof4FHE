module
public import FormalProof4FHE.TFHE.PBSInspectCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Inspect
open Double Triple.Dormant
theorem enough (g B : ℕ) {c : ℚ} (hc : c ≤ 1/2^40) (hl : g ≤ B) :
    g*c ≤ Verifier.charge B := by
  rw [Verifier.charge,←mul_one_div]
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))

theorem accepts86 {n : ℕ} (os : List Op) (h : Balanced.bounds n 4100 os) :
    passes n 86 os.length os := by
  rw [passes,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨by decide +kernel,Or.inl ?_⟩
  simp only [test,Bool.or_eq_true]
  refine Or.inl (Or.inr ?_)
  rw [localFit,Bool.and_eq_true]
  exact ⟨decide_eq_true (enough _ _ (by decide +kernel) le_rfl),complete os h⟩

theorem twelve86 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : ∀ i, Layer.depth (Program.program (n+1) g) i ≤ 12) :
    checkProgram (n+1) 86 g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,valid,equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  have hc := accepts86 _ (Balanced.shallow _ n h (by decide))
  rwa [Program.length_program] at hc
end Circuit.Inspect
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
