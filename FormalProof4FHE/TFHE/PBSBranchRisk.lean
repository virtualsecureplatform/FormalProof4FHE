module
public import FormalProof4FHE.TFHE.PBSBranchReject
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

variable (d : ℕ)

abbrev Incident := Setup stock → Twiddles → Tree → Tree → Bool → Bool → Bool → ℕ → Sample → Prop

def atGate (P : Incident) (os : List Op) (o : Op) (v : Batch (n+1)) :=
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  let b := Shared.Circuit.source bits
  P (secret v.1) t (tree f os a.1) (tree f os a.2)
    (logic b os a.1) (logic b os a.2) (decide (a.1 = a.2)) d v.2.2

theorem unpaid (os : List Op) (o : Op) (v : Batch (n+1))
    (h : atGate bits t d gap os o v) :
    ¬FourStep.verified bits t os o v ∧ Route.untested bits t os o v :=
  ⟨reject _ _ _ _ _ _ _ _ _ h,reject_old _ _ _ _ _ _ _ _ _ h⟩

theorem split_gate (os : List Op) (o : Op) (v : Batch (n+1)) (hk : ¬exceptional v.1)
    (h : FourStep.miss d bits t os o v) :
    atGate bits t d measured os o v ∨ atGate bits t d gap os o v := by
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) = tree f os a.2 :=
    by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have ht := FourStep.swap_miss d bits t os o v h
  simp only [FourStep.miss,Coupled.accurate,eval_tree] at ht
  unfold a f at he
  refine classify _ _ _ _ _ _ _ _ _ (not_not.mp (not_or.mp hk).1) ht.1 ?_ ?_
  · rw [he]
    exact ht.2.1
  rw [he]
  exact ht.2.2

theorem risk_bound (c : ℕ) (z : Coupled.Certificate) (qs : List (Coupled.Certificate × ℕ))
    (hc : Coupled.validBands d z qs) (hb : FourStep.total z qs 1 ≤ (c:ℝ)/2^50)
    (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ atGate bits t d measured os o v} ≤
      (c:ℝ)/2^50 := by
  let f := Shared.Circuit.source bits
  let a := ordered o
  let A := fun i => fun (k : Secret) (m : Inputs (n+1)) => tree (Circuit.inputs bits k m) os i
  let F := atGate bits t d measured os o
  have hh (k) (hk : ¬exceptional k) (q : Coupled.Certificate) (ha : Coupled.accepts q)
      (hd : q.limits.d = d) (hl : FitsKey q.limits (secret k)) :
      ((inputLaw rows (n+1)).prod (law rows)).real {w | F (k,w)} ≤ FourStep.cost q := by
    apply Gates.average _ _ (FourStep.cost_nonneg q)
    intro m
    have ht := measured_bound (secret k) t (A a.1 k m) (A a.2 k m)
      (logic f os a.1) (logic f os a.2) (decide (a.1 = a.2)) rows q ha hl
      (not_not.mp (not_or.mp hk).2)
    rw [hd] at ht
    exact ht
  have hu := FourStep.mixed _ F d hh z qs hc (fun _ => True) 1 (by simp)
  refine (measureReal_mono ?_).trans (hu.trans hb)
  exact fun _ hv => ⟨⟨hv.1,trivial⟩,hv.2⟩

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
