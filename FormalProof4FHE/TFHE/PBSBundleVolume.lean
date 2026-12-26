module
public import FormalProof4FHE.TFHE.PBSBundleWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)

open Smooth (Space suffix band)
open CellShift (Noise spread)

theorem slice_bound (w : ℕ) (z : ℤ) :
    (𝔼 x : Word, flag (band w (z-x.val))) ≤ w/4294967296 := by
  let P := fun (i : Fin w) (x : Word) => z - x.val ≡ i.val [ZMOD 2^32]
  have hu (i : Fin w) : (𝔼 x, flag (P i x)) ≤ 1/Fintype.card Word := by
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
  norm_num [Word,div_eq_mul_inv]

set_option exponentiation.threshold 18000 in
theorem window_bound (w : Suffix → ℕ) (z : Suffix → ℤ) :
    (𝔼 x, flag (window w z x)) ≤ (∏ i, (w i:ℝ)) / 4294967296^394 := by
  let P (i : Suffix) (u : Word) := band (w (rearAt i)) (z i - u.val)
  have hp (x : Space) : flag (window w z x) = ∏ i, flag (P i (x i)) := by
    change flag (∀ i, P i (x i)) = _
    by_cases hy : ∀ i, P i (x i)
    · simp [hy]
    rw [flag_false hy]
    obtain ⟨i,hi⟩ := not_forall.mp hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_false hi)).symm
  simp only [hp]
  rw [Four.product_mean (fun i u => flag (P i u))]
  refine le_trans (Finset.prod_le_prod₀
    (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
    (fun i _ => slice_bound (w (rearAt i)) (z i))) ?_
  let e : Suffix ≃ Suffix := ⟨rearAt,rearAt,Chronology.invol,Chronology.invol⟩
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact le_of_eq (congrArg (fun u : ℝ => u/4294967296^394)
    (Equiv.prod_comp e fun i => (w i:ℝ)))
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
