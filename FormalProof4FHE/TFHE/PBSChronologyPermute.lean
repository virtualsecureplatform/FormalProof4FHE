module
public import FormalProof4FHE.TFHE.PBSChronologyStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem swap (os : List Op) (o : Op) (v : Batch (n+1))
    (h : Coupled.fault d bits t os o v) : Coupled.fault d bits t os o.swap v := by
  refine ⟨h.2.1,h.1,fun he => h.2.2 ?_⟩
  rw [Coupled.accurate,Cone.gate_value,Cone.gate_logic] at he ⊢
  rw [Layer.commute]
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  rw [hc]
  exact he

theorem renamed (os : List Op) (o : Op) (v : Batch (n+1))
    (h : Coupled.fault d bits t os o v) :
    Coupled.fault d bits t (Cone.distinct n os) (Cone.rename (Cone.compress n os) o) v := by
  let f := Circuit.inputs bits v.1 v.2.1
  let b := Shared.Circuit.source bits
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  have hh (j) : b (j%(n+1)) = b j := congrArg bits (Cone.reduce_mod j)
  have hf (j) : f (j%(n+1)) = f j := by
    simp only [f,Circuit.inputs,Shared.Circuit.source,Cone.reduce_mod]
  have hl := Cone.compressed Gate.nand.truth (Shared.Circuit.source bits) hc n hh os
  have hm := Cone.compressed _ (Circuit.inputs bits v.1 v.2.1) (Layer.commute (withRing (secret v.1) v.2.2.1) v.2.2.2.1 t v.2.2.2.2)
    n hf os
  simp only [Cone.eval_logic] at hl
  simp only [Cone.eval_wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2] at hm
  simp only [Coupled.fault,Coupled.accurate,Cone.gate_value,Cone.gate_logic,Cone.rename,hl,hm]
  exact h
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
