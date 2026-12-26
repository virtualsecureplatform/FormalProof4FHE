module
public import FormalProof4FHE.TFHE.PBSFourStepBands
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Circuit
open Coupled (accurate)
set_option exponentiation.threshold 8192
variable {n : ℕ} (d : ℕ) (bits : Fin (n+1) → Bool) (t : Twiddles)

def miss (os : List Op) (o : Op) (v : Batch (n+1)) :=
  accurate 55 bits t v os o.1 ∧ accurate 55 bits t v os o.2 ∧
    ¬ accurate d bits t v (o::os) 0

def verified (os : List Op) (o : Op) (v : Batch (n+1)) :=
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  let b := Shared.Circuit.source bits
  tests (secret v.1) t (tree f os a.1) (tree f os a.2)
    (logic b os a.1) (logic b os a.2) (decide (a.1 = a.2)) v.2.2.1 v.2.2.2.2 v.2.2.2.1

def paidHere (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬exceptional v.1 ∧ miss d bits t os o v ∧ verified bits t os o v

theorem swap_miss (os : List Op) (o : Op) (v : Batch (n+1)) (h : miss d bits t os o v) :
    miss d bits t os (ordered o) v := by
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
    ¬exceptional v.1 ∧ paid (secret v.1) t (tree f os a.1) (tree f os a.2)
      (logic b os a.1) (logic b os a.2) (decide (a.1 = a.2)) d v.2.2 := by
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) = tree f os a.2 :=
    by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have ht := swap_miss d bits t os o v h.2.1
  simp only [miss,accurate,eval_tree] at ht
  unfold a f at he
  refine ⟨h.1,?_,?_,?_,h.2.2⟩
  · exact ht.1
  · rw [he]
    exact ht.2.1
  rw [he]
  exact ht.2.2

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
