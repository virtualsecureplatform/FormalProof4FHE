module
public import FormalProof4FHE.TFHE.PBSTransportBridge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
theorem bin_eq {u v : Vector} (h : Stride.Same u v) : angles u = angles v := by
  funext i
  have hi := h i
  norm_num [nearest,halfStep] at hi
  apply Fin.ext
  simp only [angles]
  omega

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)
  (rows : RowLaws stock)

def mobile (w : Batch (n+1)) :=
  Stride.Shiftable (record (withRing (secret w.1) w.2.2.1) t w.2.2.2.2
    (operandTree bits os w o.1) (operandTree bits os w o.2) w.2.2.2.1)

theorem moving : dominated (stockLaw rows (n+1)) (mobile bits t os o)
    (view bits t os o) observe 1 := by
  intro y
  rw [one_mul]
  refine lift_stock rows
    (fun w : Batch (n+1) => mobile bits t os o w ∧ observe w (view bits t os o w) = y)
    (fun k R r u => (k,R,r,angles u) = y) ?_
  intro k m R r
  let A := fun i => tree (Circuit.inputs bits k m) os i
  let f := fun u => flag ((k,R,r,angles u) = y)
  have ht (u v) (h : Stride.Same u v) : f u = f v := by simp only [f,bin_eq h]
  refine le_trans ?_ (Stride.dominate (withRing (secret k) R) t r (A o.1) (A o.2)
    f (fun _ => flag_nonneg _) ht)
  refine Finset.expect_le_expect fun W _ => ?_
  let w : Batch (n+1) := (k,m,R,W,r)
  change flag (mobile bits t os o w ∧ observe w (view bits t os o w) = y) ≤
    flag (mobile bits t os o w) * flag (observe w (view bits t os o w) = y)
  by_cases hm : mobile bits t os o w <;> simp [hm]

theorem compare_rank (P : Batch (n+1) → Prop) {k : ℝ} (hk : 1 ≤ k) :
    excess bits t os o rows P k ≤
      (stockLaw rows (n+1)).real {w | P w ∧ ¬mobile bits t os o w} :=
  reduce _ _ _ _ _ (grow _ _ _ _ (moving bits t os o rows) hk) _

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
