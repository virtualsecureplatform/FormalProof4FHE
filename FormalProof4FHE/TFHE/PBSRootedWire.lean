module
public import FormalProof4FHE.TFHE.PBSRootedProfile
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Chronology (graph number edge clean)
open Cone (Slice rename includeGate demand slice)
variable (n : ℕ) (os : List Op)

theorem in_range (js : List ℕ) (i : ℕ) (hi : i ∈ js) (hx : i < os.length) :
    (slice n os js).index i < (slice n os js).code.length := by
  induction os generalizing js i with
  | nil => contradiction
  | cons p ps ih =>
    rw [slice]
    cases i with
    | zero =>
      rw [ite_eq_left hi,includeGate]
      split
      next j hj => exact Radius.lookup_lt _ _ j hj
      exact Nat.zero_lt_succ _
    | succ i =>
      have ht := ih _ i (Cone.demand_succ p js i hi) (Nat.lt_of_succ_lt_succ hx)
      split
      · rw [includeGate]
        split
        · exact ht
        exact Nat.succ_lt_succ ht
      exact ht

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)

def missed (os : List Op) (js : List ℕ) (v : Batch (n+1)) :=
  ∃ i ∈ js, i < os.length ∧ ¬ Tilt.wordOK d (secret v.1)
    (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os v.2.2 i)
    (logic (Shared.Circuit.source bits) os i)

theorem agrees (js : List ℕ) (i : ℕ) (hi : i ∈ js) (v : Batch (n+1)) :
    Tilt.wordOK d (secret v.1)
    (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) (slice n os js).code v.2.2 ((slice n os js).index i))
    (logic (Shared.Circuit.source bits) (slice n os js).code ((slice n os js).index i)) ↔
    Tilt.wordOK d (secret v.1)
    (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os v.2.2 i)
    (logic (Shared.Circuit.source bits) os i) := by
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  have hh : ∀ j, Shared.Circuit.source bits (j%(n+1)) = Shared.Circuit.source bits j :=
    fun j => congrArg bits (Cone.reduce_mod j)
  have hf : ∀ j, Circuit.inputs bits v.1 v.2.1 (j%(n+1)) = Circuit.inputs bits v.1 v.2.1 j := by
    intro j
    simp only [Circuit.inputs,Shared.Circuit.source,Cone.reduce_mod]
  have hl := Cone.slice_eq _ _ hc n hh os js i hi
  have hm := Cone.slice_eq _ _ (Layer.commute (withRing (secret v.1) v.2.2.1)
    v.2.2.2.1 t v.2.2.2.2) n hf os js i hi
  simp only [Cone.atIndex,Cone.eval_logic] at hl
  simp only [Cone.atIndex,Cone.eval_wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2] at hm
  rw [hl,hm]

theorem locate (js : List ℕ) (v : Batch (n+1)) (h : missed bits t d os js v) :
    Tilt.failure bits t d (slice n os js).code v := by
  obtain ⟨i,hi,hx,hn⟩ := h
  exact ⟨_,in_range n os js i hi hx,fun h => hn ((agrees os bits t d js i hi v).mp h)⟩
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
