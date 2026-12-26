module
public import FormalProof4FHE.TFHE.PBSTransportResult
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)
local notation "A" => logic (Shared.Circuit.source bits) os (Prod.fst o)
local notation "B" => logic (Shared.Circuit.source bits) os (Prod.snd o)

def operandTree (w : Batch (n+1)) (i : ℕ) :=
  tree (Circuit.inputs bits w.1 w.2.1) os i

def view (w : Batch (n+1)) :=
  observed (withRing (secret w.1) w.2.2.1) t w.2.2.2.2 (operandTree bits os w o.1)
    (operandTree bits os w o.2) w.2.2.2.1

def near (w : Batch (n+1)) :=
  inWindow (secret w.1) t w.2.2.1 w.2.2.2.2 (operandTree bits os w o.1)
    (operandTree bits os w o.2) A B w.2.2.2.1

def missed (d : ℕ) (w : Batch (n+1)) :=
  ¬exceptional w.1 ∧ Coupled.fault d bits t os o w ∧ near bits t os o w

theorem actual (d : ℕ) (w : Batch (n+1)) (h : missed bits t os o d w) :
    adverse t A B d w (view bits t os o w) := by
  let s := secret w.1
  let R := w.2.2.1
  let W := w.2.2.2.1
  let r := w.2.2.2.2
  let a := operandTree bits os w o.1
  let b := operandTree bits os w o.2
  have hm : Aggregate.misses s t R r a b A B W d := by
    have ht := h.2.1
    simp only [Coupled.fault,Coupled.accurate,eval_tree] at ht
    exact ht
  have he := Coupled.rotate s t R r a b A B W d (not_not.mp (not_or.mp h.1).1) hm h.2.2
  have hp := realized s t r a b R W
  obtain ⟨k,hk⟩ := near_cell s t r A B hp h.2.2
  let u := view bits t os o w
  let c := offsets A B s u k
  have hc : cell (current s t r a b R W) = cell (Triple.reference s u c (keyErrors r) t) :=
    hk.trans (pilot_cell s u c (keyErrors r) t rfl).symm
  exact ⟨h.1,k,Coupled.preserve s t u hp (ref_repr s t r u c) hc d R he⟩

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
