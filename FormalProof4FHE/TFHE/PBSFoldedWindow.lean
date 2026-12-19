module
public import FormalProof4FHE.TFHE.PBSFoldedDensity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
theorem slice_bound (z : ℤ) :
    (𝔼 x : Word, flag (band 283768 (z-x.val))) ≤ 283768/4294967296 := by
  let P := fun (i : Fin 283768) (x : Word) => z - x.val ≡ i.val [ZMOD 2^32]
  have hu (i : Fin 283768) : (𝔼 x, flag (P i x)) ≤ 1/Fintype.card Word := by
    apply Five.unique_bound
    intro x y hx hy
    apply Fin.ext
    norm_num [P,Word,Int.ModEq] at hx hy
    omega
  refine le_trans ?_ ((Four.sum_bound P hu).trans ?_)
  · refine Finset.expect_le_expect fun x _ => monoFlag ?_
    rintro ⟨e,hg,hl,he⟩
    refine ⟨⟨e.toNat,by omega⟩,?_⟩
    simpa only [P,Int.toNat_of_nonneg hg] using he
  norm_num [Word]

def window (z : Suffix → ℤ) (x : Space) :=
  ∀ i, band 283768 (z i - (x i).val)

set_option exponentiation.threshold 18000 in
theorem window_bound (z : Suffix → ℤ) : (𝔼 x, flag (window z x)) ≤ volume := by
  refine (product_flag _ _ (fun i => slice_bound (z i))).trans ?_
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  exact le_rfl
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
