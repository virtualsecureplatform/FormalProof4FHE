module
public import FormalProof4FHE.TFHE.PBSRectangleStrip
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
/-- If 0 ≤ a,b,c,d < W and a+d = b+c, use |a-b| and two
coordinates in the remaining interval. Either orientation may be used
at equality. The redundant count on the diagonal is harmless. -/
abbrev Choice (w : ℕ) := Bool × (Σ j : Fin w, Fin (j.val+1) × Fin (j.val+1))
abbrev Places := Choice 306688

theorem squares (w : ℕ) :
    6 * (∑ i : Fin w, (i.val+1)*(i.val+1)) = w*(w+1)*(2*w+1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,mul_add 6 _ _,ih]
    ring

theorem size (w : ℕ) : 3 * Fintype.card (Choice w) = w*(w+1)*(2*w+1) := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,←mul_assoc]
  exact squares w

theorem exact_size (w : ℕ) : Fintype.card (Choice w) = w*(w+1)*(2*w+1)/3 := by
  have h := Rectangle.size w
  omega

theorem places : Fintype.card Places = 19230971097266688 := by
  unfold Places
  rw [exact_size]
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
