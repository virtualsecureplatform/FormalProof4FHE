module
public import FormalProof4FHE.TFHE.PBSSlideInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 1024

def travels (f : Field → Cipher) :=
  ∀ i : Suffix, ∃ x : ℤ, ∀ u, Five.word i (f u) ≡ x - 256*(u i).val [ZMOD 2^32]

theorem one_pattern (f : Field → Cipher) (h : travels f) (p : Pattern) :
    (𝔼 u, flag (pattern (f u) = p)) ≤ 1/2^980 := by
  by_cases hp : ∃ v, pattern (f v) = p
  · obtain ⟨v,hv⟩ := hp
    choose x hx using h
    refine le_trans ?_ ((product_flag (fun i (j : Fiber.Test) =>
      closeTo 262212 (Five.word i (f v) - x i + 256*j.val)) _ (fun i => at_most _)).trans ?_)
    · apply Finset.expect_le_expect
      intro u _
      apply monoFlag
      intro hu i
      obtain ⟨q,hq⟩ := close_words _ _ (hv.trans hu.symm) i
      refine ⟨q,hq.of_eq (Int.ModEq.sub_right _ ?_) (by decide)⟩
      symm;refine ((hx i u).sub_left _).trans ?_
      apply congrArg (fun z : ℤ => z % 2^32)
      ring
    rw [Fintype.card_fin,show switched stock = 394 by rfl]
    norm_num
  simp only [not_exists] at hp
  simp [hp]

theorem no_pivot (f : Field → Cipher) (h : travels f) (cs : List Cipher) (hc : cs.length ≤ 846) :
    (𝔼 u, flag (¬ Free ⟨cs,f u⟩)) ≤ 1/2^134 := by
  refine le_trans ?_ ((Four.sum_bound (fun i : Labels => fun u => pattern (f u) = targets cs i)
    (fun i => one_pattern _ h _)).trans ?_)
  · exact Finset.expect_le_expect fun u _ => monoFlag (caught cs hc _)
  rw [card_labels]
  norm_num

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
