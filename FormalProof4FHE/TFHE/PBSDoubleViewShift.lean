module
public import FormalProof4FHE.TFHE.PBSDiagonalEdge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Rectangle (Book)
set_option exponentiation.threshold 50000
variable (x z y d : Space)

theorem invariant {x y z w : Space} (h : x+y = z+w) (i : Suffix) :
    Rectangle.pair x y i ≡ Rectangle.pair z w i [ZMOD 2^32] := by
  have hm : ((x i)+(y i)).val = ((z i)+(w i)).val := congrArg Fin.val (congrFun h i)
  simp only [Fin.val_add] at hm
  unfold Rectangle.pair Int.ModEq
  omega

theorem same (q : Book) (w : Space) :
    Rectangle.allowed q (x+d) (z+d) (y+(-d)) (w+(-d)) ↔ Rectangle.allowed q x z y w := by
  have hx := invariant (show x+d+(y+(-d)) = x+y by abel)
  have hz := invariant (show y+(-d)+(z+d) = y+z by abel)
  have hw := invariant (show x+d+(w+(-d)) = x+w by abel)
  exact ⟨fun ⟨ha,hb,hc⟩ => ⟨fun i => (hx i).symm.trans (ha i),
    fun i => (hz i).symm.trans (hb i),fun i => (hw i).symm.trans (hc i)⟩,
    fun ⟨ha,hb,hc⟩ => ⟨fun i => (hx i).trans (ha i),
      fun i => (hz i).trans (hb i),fun i => (hw i).trans (hc i)⟩⟩

def table (x z : Space) := 𝔼 y, flag (Rectangle.possible (x,z) y)

theorem pos : 0 ≤ table x z :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem shift : table (x+d) (z+d) = table x z := by
  symm
  refine Fintype.expect_equiv (Equiv.prodCongr (Equiv.addRight (-d)) (Equiv.addRight (-d))) _ _ ?_
  intro w
  refine congrArg flag (propext (exists_congr fun q => ?_))
  exact (same x z w.1 d q w.2).symm

theorem total : (𝔼 x, 𝔼 y, table x y) ≤ 1/2^2594 := by
  simpa only [table,← Finset.univ_product_univ,Finset.expect_product] using Rectangle.uniform

theorem row : (𝔼 y, table x y) ≤ 1/2^2594 := by
  refine le_trans ?_ total
  apply Finset.le_expect Finset.univ_nonempty
  intro z _
  refine (Fintype.expect_equiv (Equiv.addRight (z-x)) _ (fun y => table z y) ?_).le
  intro y
  have h := shift x y (z-x)
  rw [show x + (z-x) = z by abel] at h
  exact h.symm

theorem column : (𝔼 x, table x y) ≤ 1/2^2594 := by
  have ht := total
  rw [Finset.expect_comm] at ht
  refine le_trans ?_ ht
  apply Finset.le_expect Finset.univ_nonempty
  intro z _
  refine (Fintype.expect_equiv (Equiv.addRight (z-y)) _ (fun x => table x z) ?_).le
  intro x
  have h := shift x y (z-y)
  rw [show y + (z-y) = z by abel] at h
  exact h.symm
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
