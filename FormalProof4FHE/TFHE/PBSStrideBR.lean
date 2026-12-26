module
public import FormalProof4FHE.TFHE.PBSStridePath
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (q : ℚ)
local notation "S" => withRing s R

def rotation (W : SwitchMasks) :=
  Shiftable (record S t r a b W) ∧ Aggregate.rotationBody s t R r a b i j q W

variable (rows : RowLaws stock)

set_option maxHeartbeats 120000 in
theorem br_bound {bits : ℕ} (ok : fits bits q Aggregate.proxy = true) :
    (dist rows).real {w | rotation s t R w.2 a b i j q w.1} ≤ 511*(1/2^(bits+1)) := by
  let g := fun w : Vector × RowWords => Aggregate.candidates s t R i j q w.1 w.2
  refine (compare_draw (rowDist rows) (fun w : Point => rotation s t R w.2 a b i j q w.1) g ?_).trans ?_
  · intro x
    refine le_trans ?_ (dominate S t x a b (fun v => flag (g (v,x))) (fun _ => flag_nonneg _)
      (fun _ _ h => candidates_same s t x R i j q h))
    apply Finset.expect_le_expect
    intro W _
    by_cases h : rotation s t R x a b i j q W
    · rw [flag_true h,flag_true h.1,one_mul]
      exact (flag_true (Aggregate.rotation_transfer s t R x a b i j q W h.2)).symm.le
    rw [flag_false h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  apply Gates.average _ _ (by positivity)
  intro v
  let A (k : Fin 511) := Set.ofPred (Aggregate.extreme q s t R v (offsets i j s v k))
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun k _ => Aggregate.fixed_tail rows q s t R v (offsets i j s v k) ok)).trans ?_))
  · intro x hx
    exact Set.mem_iUnion.mpr hx
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_rfl


end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
