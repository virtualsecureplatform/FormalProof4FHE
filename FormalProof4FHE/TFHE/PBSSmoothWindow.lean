module
public import FormalProof4FHE.TFHE.PBSSmoothTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
/-- A doubled word has two possible preimages, but its displacement
has fixed parity. Charge both using the same count as a single word. -/
abbrev Bin := Fin 153344 × Fin 2

def bucket (reuse : Bool) (z : ℤ) (j : Bin) (x : Word) :=
  ∃ e : ℤ, z-factor reuse*x.val ≡ e [ZMOD 2^32] ∧ e/2 = j.1.val ∧
    (if reuse then (x.val:ℤ)/2147483648 else e%2) = j.2.val

theorem bucket_unique (reuse : Bool) (z : ℤ) (j : Bin) (x y : Word)
    (hx : bucket reuse z j x) (hy : bucket reuse z j y) : x = y := by
  obtain ⟨e,he,hh,hu⟩ := hx
  obtain ⟨f,hf,ht,hv⟩ := hy
  have hm := he.sub hf
  apply Fin.ext
  cases reuse <;> norm_num [factor,Int.ModEq] at hm hu hv <;> omega

theorem band_bound (reuse : Bool) (z : ℤ) :
    (𝔼 x : Word, flag (band 306688 (z-factor reuse*x.val))) ≤ 306688/4294967296 := by
  refine le_trans ?_ ((Four.sum_bound (bucket reuse z)
    (fun j => Five.unique_bound _ (bucket_unique reuse z j))).trans ?_)
  · apply Finset.expect_le_expect
    intro x _
    apply monoFlag
    rintro ⟨e,he,hh,hu⟩
    let u := if reuse then (x.val:ℤ)/2147483648 else e%2
    have hl : 0 ≤ u ∧ u < 2 := by unfold u; split <;> omega
    refine ⟨(⟨(e/2).toNat,by omega⟩,⟨u.toNat,by omega⟩),e,hu,?_,?_⟩
    · simp only
      omega
    exact (Int.toNat_of_nonneg hl.1).symm
  norm_num [Bin,Word,Fintype.card_prod]

def window (reuse : Bool) (z : Suffix → ℤ) (x : Space) :=
  ∀ i, band 306688 (z i - factor reuse*(x i).val)

set_option exponentiation.threshold 18000 in
theorem window_bound (reuse : Bool) (z : Suffix → ℤ) :
    (𝔼 x, flag (window reuse z x)) ≤ 1/2^5426 := by
  refine (product_flag _ _ (fun i => band_bound reuse (z i))).trans ?_
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
