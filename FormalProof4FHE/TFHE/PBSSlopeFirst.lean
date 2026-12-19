module
public import FormalProof4FHE.TFHE.PBSSlopeInner
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (many targets)
def level (i : ℕ) := 108+11*i

variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
  (v : Exposure.Trace ρ) (a b i : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)

theorem clip_first (hb : b < a) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ ¬excluded v b (level i) R (v.get R z b) ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z)))^2 ≤
    2^w.card * 𝔼 R, 𝔼 z, 𝔼 u, 𝔼 t, flag (v.ok R z b ∧ ¬excluded v b (level i) R (v.get R z b) ∧
      applied s a (v.get R z) (F R u) = applied s a (v.get R z) (F R t)) := by
  rw [Finset.mul_expect]
  refine (Smooth.square _).trans (Finset.expect_le_expect ?_)
  intro R _
  rw [Finset.mul_expect]
  refine (Smooth.square _).trans (Finset.expect_le_expect ?_)
  intro z _
  by_cases h : v.ok R z a ∧ ¬excluded v b (level i) R (v.get R z b)
  · simp only [h.1,h.2,v.earlier R z a b hb h.1,not_false_eq_true,true_and]
    refine (many (targets w (v.get R z)) (fun u => applied s a (v.get R z) (F R u))).trans ?_
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _) (Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => flag_nonneg _)
  have hh : ∀ P, ¬(v.ok R z a ∧ ¬excluded v b (level i) R (v.get R z b) ∧ P) :=
    fun _ hu => h ⟨hu.1,hu.2.1⟩
  simp only [flag_false (hh _),Fintype.expect_const]
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
