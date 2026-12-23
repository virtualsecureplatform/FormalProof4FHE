module
public import FormalProof4FHE.TFHE.PBSTentArea
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
/-- Twice the cost. The narrow extra triangle pays for averaging
two independent coordinate offsets in the counting argument. -/
def fee (z : ℤ) :=
  2 * (2*tri 182187 z - tri 79957 z) + tri 22272 z

theorem fee_eq (z : ℤ) :
    fee z + 2*tri 79957 z = 4*tri 182187 z + tri 22272 z := by
  unfold fee tri
  omega

theorem sum_fee {α : Type} [Fintype α] (f : α → ℤ)
    (h : ∀ n : ℕ, n ≤ 2147483648 → (∑ x, tri n (f x)) = n*n) :
    (∑ x, fee (f x)) = 120478210162 := by
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset α)) rfl (fun i _ => fee_eq (f i))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,h 79957 (by decide),
    h 182187 (by decide),h 22272 (by decide)] at hs
  omega

theorem area :
    (∑ x : Word, fee (centered ((x.val:ℤ)-2147483648))) = 120478210162 :=
  sum_fee (fun x : Word => centered ((x.val:ℤ)-2147483648)) centered_sum

theorem wrap (x y : ℤ) (h : x ≡ y [ZMOD 2^32]) :
    centered x = centered y := by
  norm_num [Int.ModEq,centered] at h ⊢
  omega

theorem small (z : ℤ) (h : -2147483648 ≤ z ∧ z < 2147483648) :
    centered z = z := by unfold centered;omega

theorem even (z : ℤ) : fee (-z) = fee z := by simp [fee,tri]

/-- The same bound covers the cost of a fixed center using
also half the cost at its neighbor. -/
theorem local_fee (z : ℤ) (hz : 0 ≤ z) :
    4*(284416-z) + 2*(tri 22272 z:ℤ) ≤
      2*(fee z:ℤ) + fee (z-262144) := by
  have h := fee_eq z
  have he := fee_eq (z-262144)
  unfold tri at *
  omega
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
