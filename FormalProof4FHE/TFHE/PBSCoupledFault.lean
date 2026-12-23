module
public import FormalProof4FHE.TFHE.PBSCoupledBands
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

def accurate (v : Batch (n+1)) (os : List Op) (i : ℕ) :=
  Aggregate.close (secret v.1) d (wires (secret v.1) t
    (Circuit.inputs bits v.1 v.2.1) os v.2.2 i) (logic (Shared.Circuit.source bits) os i)

def fault (os : List Op) (o : Op) (v : Batch (n+1)) :=
  accurate 42 bits t v os o.1 ∧ accurate 42 bits t v os o.2 ∧
    ¬ accurate d bits t v (o::os) 0

def paidHere (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬exceptional v.1 ∧ fault d bits t os o v ∧
    test (secret v.1) t (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1) os o v.2.2

theorem swap_fault (os : List Op) (o : Op) (v : Batch (n+1)) (h : fault d bits t os o v) :
    fault d bits t os (ordered o) v := by
  unfold ordered
  split
  · refine ⟨h.2.1,h.1,fun he => h.2.2 ?_⟩
    rw [accurate,Cone.gate_value,Cone.gate_logic] at he ⊢
    rw [Layer.commute]
    have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
      fun a b => by simp [Gate.truth,Bool.and_comm]
    rw [hc]
    exact he
  exact h

theorem paid_tree (os : List Op) (o : Op) (v : Batch (n+1)) (h : paidHere d bits t os o v) :
    let a := ordered o
    let f := Circuit.inputs bits v.1 v.2.1
    let b := Shared.Circuit.source bits
    ¬exceptional v.1 ∧ Aggregate.paid (secret v.1) t (tree f os a.1) (tree f os a.2)
      (logic b os a.1) (logic b os a.2) (decide (a.1 = a.2)) d v.2.2 := by
  refine ⟨h.1,?_,h.2.2⟩
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) = tree f os a.2 :=
    by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have ht := swap_fault d bits t os o v h.2.1
  simp only [fault,accurate,eval_tree] at ht
  unfold Aggregate.misses
  rw [he]
  exact ht

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
