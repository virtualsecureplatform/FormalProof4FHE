module
public import FormalProof4FHE.TFHE.PBSPolarCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Key) (m : Inputs 1)

/-- Reindex the original primary masks by every vector, retaining
the lower five bits as well as the rounded angles. -/
def slide (v : Vector) : Equiv.Perm (MasksIn 1) :=
  Equiv.piCongrRight fun _ =>
    (Triple.shift ⟨0,false,0,none⟩ v).prodCongr (Equiv.refl _)

def move (m : Inputs 1) (v : Vector) : Inputs 1 := (slide v m.1,m.2)
def observed := maskOf k (Merge.initial b k m)
def body := (path (secret k.1) t k.2 (Merge.initial b k m)).addr.body

theorem mask_move (v : Vector) :
    observed b k (move m v) = observed b k m + v := by
  let c : Child := ⟨(m.1 0).2,Shared.Circuit.source b 0,m.2 0,none⟩
  funext i
  exact (Triple.shifted (withRing (secret k.1) k.2.1) c (m.1 0).1 v).addr_shift
    (keyErrors k.2.2.2) k.2.2.1 (some i)

theorem body_move (v : Vector) :
    (body t b k (move m v):Z) = (body t b k m:Z) + changeAt (secret k.1) v none := by
  let c : Child := ⟨(m.1 0).2,Shared.Circuit.source b 0,m.2 0,none⟩
  exact (Triple.shifted (withRing (secret k.1) k.2.1) c (m.1 0).1 v).addr_shift
    (keyErrors k.2.2.2) k.2.2.1 none

theorem dot_cast (s : Setup stock) (v : Vector) : (dot s v:Z) = changeAt s v none := by
  simp only [dot,lift,changeAt,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Fin.cast_val_eq_self]

theorem difference (u v : Vector) :
    body t b k (move m u) - body t b k (move m v) ≡
      dot (secret k.1) (observed b k (move m u)) -
      dot (secret k.1) (observed b k (move m v)) [ZMOD 65536] := by
  apply CellShift.cast
  rw [Int.cast_sub,Int.cast_sub,body_move,body_move,mask_move,mask_move,dot_cast,dot_cast]
  simp only [changeAt,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_sub_add_left_eq_sub]
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
