module
public import FormalProof4FHE.TFHE.PBSSmoothList
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
open Slide (travels)

def segment (z : ℤ) (j : Fin 1024) (x : Fiber.Test) :=
  ∃ e : ℤ, z-256*x.val ≡ e [ZMOD 2^32] ∧ e/256 = j.val

theorem segment_unique (z : ℤ) (j : Fin 1024) (x y : Fiber.Test)
    (hx : segment z j x) (hy : segment z j y) : x = y := by
  obtain ⟨e,he,hh⟩ := hx
  obtain ⟨f,hf,ht⟩ := hy
  have hm := he.sub hf
  rw [show z - 256*x.val - (z - 256*y.val) = 256*((y.val:ℤ) - x.val) by ring] at hm
  norm_num [Int.ModEq] at hm
  apply Fin.ext
  omega

theorem segment_bound (z : ℤ) :
    (𝔼 x : Fiber.Test, flag (band 262144 (z-256*x.val))) ≤ 1/2^14 := by
  refine le_trans ?_ ((Four.sum_bound (segment z)
    (fun j => Five.unique_bound _ (segment_unique z j))).trans ?_)
  · apply Finset.expect_le_expect
    intro x _
    apply monoFlag
    rintro ⟨e,he,hh,hu⟩
    refine ⟨⟨(e/256).toNat,by omega⟩,e,hu,?_⟩
    simp only
    omega
  norm_num [Fiber.Test]

set_option exponentiation.threshold 8192 in
theorem uniform_marks (f : Slide.Field → Cipher) (h : travels f) (p : Signed.Fingerprint) :
    (𝔼 u, flag (Signed.marks (f u) = p)) ≤ 1/2^5516 := by
  choose x hx using h
  let z i := x i - expandedWord (Five.word i (representative p)) 2 7 + 131072
  refine le_trans ?_ ((product_flag (fun i (j : Fiber.Test) =>
    band 262144 (z i - 256*j.val)) _ (fun i => segment_bound _)).trans ?_)
  · apply Finset.expect_le_expect
    intro u _
    apply monoFlag
    intro hu i
    obtain ⟨e,he,hh,ht⟩ := residual (Five.word i (f u))
    rw [represented _ _ hu] at ht
    refine ⟨e+131072,by omega,by omega,?_⟩
    refine Int.ModEq.trans ?_ ((((hx i u).symm.sub_right _).trans ht).add_right 131072)
    apply congrArg (fun z : ℤ => z % 2^32)
    unfold z
    ring
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
