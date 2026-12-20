module
public import FormalProof4FHE.TFHE.PBSTwoWeightsProduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable (w : Weight)
open Quarter (amount column signed)
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

def bill (y : Log n ColumnLaw.Cell) :=
  ∏ j, charge w s x i (ColumnLaw.info s x R S U V y j) (y j)

theorem bill_nonneg (y : Log n ColumnLaw.Cell) : 0 ≤ bill w s x i R S U V y :=
  Finset.prod_nonneg fun _ _ => positive w _ _ _ _ _

theorem sum_bill (h : Prior R) : (∑ y, bill w s x i R S U V y) ≤ (1+w.val)^n := by
  refine (Harmonic.tree (ColumnLaw.info s x R S U V) (fun _ => charge w s x i) (fun _ => 1+w.val)
    (ColumnLaw.predictable s x R S U V h) (fun _ _ _ => positive w _ _ _ _ _)
    (fun _ => add_nonneg zero_le_one w.property.1) (fun _ _ => total w _ _ _ _)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem mode_le (k : Tuple n) (y : Log n ColumnLaw.Cell) :
    ‖part s x i R S U V k y‖ ≤ (scale w k)⁻¹ * bill w s x i R S U V y := by
  rw [le_inv_mul_iff₀ (scale_pos w k)]
  simp only [scale,part,Harmonic.mode,norm_prod,←Finset.prod_mul_distrib,bill]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (gain_pos w _).le (norm_nonneg _))
    (fun j _ => interpolated w s x i (ColumnLaw.info s x R S U V y j)
      (y j) (k j) (Harmonic.shift s x i (R y) j))
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
