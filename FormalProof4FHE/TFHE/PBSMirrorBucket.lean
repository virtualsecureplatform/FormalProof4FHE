module
public import FormalProof4FHE.TFHE.PBSProfileLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
/-- Reverse just the two lowest bits. Every block of four consecutive
residues lives on one side of the nearest-rounding tie. -/
def reflect (j : Fin 32) : Fin 32 :=
  ⟨4*(j.val/4)+3-j.val%4,by omega⟩

theorem twice (j : Fin 32) : reflect (reflect j) = j := by
  apply Fin.ext
  simp only [reflect]
  omega

def mirror : Equiv.Perm LowFields :=
  let f := fun u : LowFields => fun i => reflect (u i)
  let h : Function.Involutive f := fun u => funext fun i => twice (u i)
  ⟨f,f,h,h⟩

theorem unit (b : Bool) (j h : Fin 32) (he : j.val / 4 = h.val / 4) :
    |2*z b j - z b h - z b (reflect h)| ≤ 3 := by
  cases b <;> norm_num [z,roundingError,reflect,halfStep,abs_le] <;> omega

theorem block (v u : Vector) (i : RoundIdx) :
    (fields (v + Stride.floor4 u) i).val / 4 =
      (fields (Stride.floor4 v + u) i).val / 4 := by
  simp only [fields,Stride.floor4,Stride.coarse,Pi.add_apply,Fin.val_add,Fin.val_mul,
    Fin.val_natCast,show (4:Z).val = 4 from rfl]
  have hv : (v i).val < 65536 := (v i).isLt
  have hu : (u i).val < 65536 := (u i).isLt
  omega

theorem coordinate (b : Bool) (j h : Fin 32) (he : j.val / 4 = h.val / 4) :
    |2*cost b j - cost b h - cost b (reflect h)| ≤ 3/32 := by
  have ht : |2*(z b j:ℝ) - z b h - z b (reflect h)| ≤ 3 := by exact_mod_cast unit b j h he
  rw [abs_le] at ht ⊢
  unfold cost
  constructor <;> linarith only [ht]

theorem error (k : BinaryKey) (v u : Vector) :
    let a := fields (v + Stride.floor4 u)
    let b := fields (Stride.floor4 v + u)
    |2*signedSum k a - signedSum k b - signedSum k (mirror b)| ≤ 1890/32 := by
  dsimp only
  rw [signedSum,signedSum,signedSum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => coordinate (k i) _ _ (block v u i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
