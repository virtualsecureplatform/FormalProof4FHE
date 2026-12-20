module
public import FormalProof4FHE.TFHE.PBSRevisitShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

theorem add {P Q S : Key → Frame → Prop}
    (h : ∀ k z, P k z → Q k z ∨ S k z) :
    mass μ P ≤ mass μ Q + mass μ S := by
  rw [from_keys,from_keys,from_keys,←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ =>
    (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact fun k => h k z

theorem subset {P Q : Key → Frame → Prop} (h : ∀ k z, P k z → Q k z) :
    mass μ P ≤ mass μ Q := by
  rw [from_keys,from_keys]
  refine Finset.expect_le_expect fun z _ => measureReal_mono ?_ (measure_ne_top _ _)
  exact fun k => h k z

def stopped (n : ℕ) (a : Key) (z : Frame) := ¬clear t z n a

/-- Replacing the primary-encryption entry charge by a uniform frame
count keeps the actual first switch rows and their errors. -/
def cost (m : ℕ) : ℝ := 1/2^2075 + (AngleCount.discount:ℝ) * Leaf.balance m

theorem grows : Monotone cost := fun _ _ h =>
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Leaf.monotone h) AngleCount.positive.le)

theorem shifts {g : ℕ} (hg : g ≤ 5517) :
    mass μ (stopped t g) ≤ cost g := by
  cases g with
  | zero =>
    have he (z : Frame) : {a | stopped t 0 a z} = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ h => h trivial)
    rw [from_keys]
    simp only [he,measureReal_empty,Fintype.expect_const]
    exact add_nonneg (by positivity) (mul_nonneg AngleCount.positive.le (Parity.charge_nonneg _))
  | succ m =>
    induction m with
    | zero =>
      refine le_trans (b := mass μ (fun a z => Merge.silent t z a)) ?_ ?_
      · exact subset rows fun a z h => by by_contra hn;exact h (entry _ _ _ hn)
      rw [from_keys]
      exact (Merge.quiet_keys rows t).trans (le_add_of_nonneg_right
        (mul_nonneg AngleCount.positive.le (Parity.charge_nonneg _)))
    | succ n ih =>
      refine le_trans ?_ ((add_le_add (ih (by omega)) (step rows t n)).trans_eq ?_)
      · refine add rows fun a z h => or_iff_not_imp_left.mpr ?_
        exact fun hn => ⟨not_not.mp hn,h⟩
      rw [cost,cost,Leaf.balance,Leaf.balance,Nat.add_sub_cancel,Nat.add_sub_cancel,
        add_assoc,←mul_add,Parity.step (by omega)]
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
