module
public import FormalProof4FHE.TFHE.PBSFineMixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

def delta (r : Fin 3) (p : Pair) :=
  64^r.val * (p.1.val:ℤ) + 64 * (64:ℤ)^r.val * p.2.val

theorem point (x v δ : ℤ) (r : Fin 3) (p : Pair) (hd : |δ| ≤ 34)
    (hv : v ≡ x + 256 * delta r p + δ [ZMOD 2^32]) :
    (signedDigit 6 3 v r:ℝ)^2/24576 ≤ grid x r p := by
  have hh : v ≡ shifted x r p.1 + 128 * (128 * (64:ℤ)^r.val * p.2.val) + δ [ZMOD 2^32] := by
    convert hv using 1
    unfold delta shifted offsetAt
    ring
  have hu : (signedDigit 6 3 v r).natAbs ≤
      height (decide (edge x r p.1)) (bin (shifted x r p.1) r p.2) := by
    by_cases h : edge x r p.1
    · simpa only [h,decide_true,height,↓reduceIte] using moved _ _ _ _ _ hd hh
    rw [interior _ _ _ _ _ _ hd hh h]
    simp [h,height]
  have hs : |(signedDigit 6 3 v r:ℝ)| ≤
      height (decide (edge x r p.1)) (bin (shifted x r p.1) r p.2) := by
    exact_mod_cast (show |signedDigit 6 3 v r| ≤
        (height (decide (edge x r p.1)) (bin (shifted x r p.1) r p.2):ℤ) from by
          rw [← Int.natCast_natAbs]; exact_mod_cast hu)
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hs.trans (le_abs_self _))) (by norm_num)

theorem row_mgf {α : Type} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f 256) (r : Fin 3) :
    (𝔼 a, Real.exp (row r (f a)/24576)) ≤ Real.exp (14331/1000) := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y : Index → Pair => hg (fun i => delta r (y i))
  apply perm_bound _ e
  intro a
  let b := fun i => grid (g a i) r
  have hm (i) : (𝔼 y, Real.exp (b i y)) ≤ Real.exp (13995/1000000) := mixture _ _
  refine le_trans ?_ ((exp_product b hm).trans (Real.exp_le_exp.mpr (by norm_num [Index])))
  apply Finset.expect_le_expect
  intro y _
  apply Real.exp_le_exp.mpr
  rw [row,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨δ,hd,hv⟩ := he y a i
  exact point _ _ _ _ _ hd hv

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
