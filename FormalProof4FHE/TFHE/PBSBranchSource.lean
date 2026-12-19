module
public import FormalProof4FHE.TFHE.PBSFourStepWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192

theorem uniform_marks (f : Field → Cipher) (h : travels f) (p : Signed.Fingerprint) :
    (𝔼 u, flag (Signed.marks (f u) = p)) ≤ 1/2^5121 := by
  by_cases hp : ∃ v, Signed.marks (f v) = p
  · obtain ⟨v,hv⟩ := hp
    choose x hx using h
    refine le_trans ?_ ((product_flag (fun i (j : Fiber.Test) =>
      small 262212 (Five.word i (f v) - x i + 256*j.val)) _ (fun i => Signed.grid_points _)).trans ?_)
    · apply Finset.expect_le_expect
      intro u _
      apply monoFlag
      intro hu i
      refine (Signed.same_word _ _ (hv.trans hu.symm) i).of_eq ?_ (by decide)
      symm;refine ((hx i u).sub_left _).trans ?_
      apply congrArg (fun z : ℤ => z % 2^32)
      ring
    rw [Fintype.card_fin,show switched stock = 394 by rfl]
    norm_num
  simp only [not_exists] at hp
  simp [hp]

theorem no_shift (f : Field → Cipher) (h : travels f) (cs : List Cipher) (hc : cs.length ≤ 2501) :
    (𝔼 u, flag (¬ Stride.Shiftable ⟨cs,f u⟩)) ≤ 1/2^119 := by
  refine le_trans ?_ ((Four.sum_bound (fun i : Signed.Codes 2501 =>
    fun u => Signed.marks (f u) = Signed.menu 2501 cs i)
      (fun _ => uniform_marks _ h _)).trans ?_)
  · exact Finset.expect_le_expect fun u _ => monoFlag (Signed.listed cs hc _)
  rw [Signed.card_codes]
  norm_num

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
