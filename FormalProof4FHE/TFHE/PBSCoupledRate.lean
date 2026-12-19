module
public import FormalProof4FHE.TFHE.PBSCoupledFault
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open Circuit
set_option exponentiation.threshold 1024
variable {n : ℕ} (d : ℕ) (bits : Fin (n+1) → Bool) (t : Twiddles)

/-- A joint price, in units of 2⁻⁵⁰, for the tested local implication.
No conditioning on either operand, test success or a secret band. -/
def Rate (d c : ℕ) := ∀ {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (os : List Op) (o : Op),
    (stockLaw rows (n+1)).real (Set.ofPred (paidHere d bits t os o)) ≤ (c:ℝ)/2^50

theorem rate_of_bands (c : ℕ) (z : Certificate) (qs : List (Certificate × ℕ))
    (hc : validBands d z qs) (hb : bill z qs 1 ≤ (c:ℝ)/2^50) : Rate d c := by
  intro n bits rows t os o
  let f := Shared.Circuit.source bits
  let a := ordered o
  let A := fun i => fun (k : Secret) (m : Inputs (n+1)) => tree (Circuit.inputs bits k m) os i
  let F := fun v : Batch (n+1) =>
    Aggregate.paid (secret v.1) t (A a.1 v.1 v.2.1) (A a.2 v.1 v.2.1)
      (logic f os a.1) (logic f os a.2) (decide (a.1 = a.2)) d v.2.2
  have hh (k) (hk : ¬exceptional k) (q : Certificate) (ha : accepts q)
      (hd : q.limits.d = d) (hl : FitsKey q.limits (secret k)) :
      ((inputLaw rows (n+1)).prod (law rows)).real {w | F (k,w)} ≤ 1 * probability q := by
    rw [one_mul]
    apply Gates.average _ _ (positive_cost q)
    intro m
    have ht := local_bound q (secret k) t (A a.1 k m) (A a.2 k m)
      (logic f os a.1) (logic f os a.2) rows (decide (a.1 = a.2)) ha hl
      (not_not.mp (not_or.mp hk).1) (not_not.mp (not_or.mp hk).2)
    rw [hd] at ht
    exact ht
  have hu := mix _ F d (zero_le_one) hh z qs hc (fun _ => True) 1 (by simp)
  rw [one_mul] at hu
  refine (measureReal_mono ?_).trans (hu.trans hb)
  intro v hv
  exact ⟨⟨hv.1,trivial⟩,(paid_tree d bits t os o v hv).2⟩

theorem rate55 : Rate 55 84 := by
  refine rate_of_bands 55 84 _ _ valid55 ?_
  simp only [bands55,bill,Nat.cast_ofNat]
  exact le_trans (le_of_eq (by ring)) costs55

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
