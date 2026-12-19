module
public import FormalProof4FHE.TFHE.PBSTiltLookup
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

def blend (u v : ℝ) : ℝ := (31/32)*u + (1/32)*v

theorem blend_add (u v a b : ℝ) :
    blend (u+a) (v+b) = blend u v + blend a b := by unfold blend; ring

theorem blend_exp (u v : ℝ) :
    Real.exp (blend u v) ≤ blend (Real.exp u) (Real.exp v) := by
  exact convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v)
    (show (0:ℝ) ≤ 31/32 by norm_num) (show (0:ℝ) ≤ 1/32 by norm_num) (by norm_num)

theorem combine {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ} {a b : ℝ}
    (hf : (𝔼 i, Real.exp (f i)) ≤ Real.exp a) (hg : (𝔼 i, Real.exp (g i)) ≤ Real.exp b) :
    (𝔼 i, Real.exp (blend (f i) (g i))) ≤ Real.exp (blend a b) := by
  rw [← div_le_one (Real.exp_pos _),Finset.expect_div]
  have hu := (div_le_one (Real.exp_pos a)).mpr hf
  have hv := (div_le_one (Real.exp_pos b)).mpr hg
  refine le_trans (b := 𝔼 i, blend (Real.exp (f i)/Real.exp a) (Real.exp (g i)/Real.exp b)) ?_ ?_
  · apply Finset.expect_le_expect
    intro i _
    rw [← Real.exp_sub,← Real.exp_sub,← Real.exp_sub,
      show blend (f i) (g i) - blend a b = blend (f i - a) (g i - b) by unfold blend; ring]
    exact blend_exp _ _
  simp only [blend,Finset.expect_add_distrib,← Finset.mul_expect,← Finset.expect_div]
  linarith only [hu,hv]

/-- Convexity applies to the two normalized moments on exactly the
same block. There is no requirement that the two projections be independent. -/
theorem blend_test (p : Trial) {f g : Stored → ℝ} {a b : ℝ}
    (hf : p.Test a (fun u => Real.exp (f u))) (hg : p.Test b (fun u => Real.exp (g u))) :
    p.Test (blend a b) (fun u => Real.exp (blend (f u) (g u))) where
  cost := by unfold blend; linarith only [hf.cost,hg.cost]
  start := by
    refine (blend_exp _ _).trans ?_
    unfold blend
    linarith only [hf.start,hg.start]
  fresh i old h := combine (hf.fresh i old h) (hg.fresh i old h)
  coarse i old h := by
    refine (combine (hf.coarse i old h) (hg.coarse i old h)).trans_eq ?_
    rw [blend_add,show blend (1/2) (1/2) = 1/2 by norm_num [blend]]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
