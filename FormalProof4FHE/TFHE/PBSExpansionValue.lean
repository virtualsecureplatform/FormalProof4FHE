module
public import FormalProof4FHE.TFHE.PBSExpansionSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

theorem same {α : Type} (N : α → α → α) (f : ℕ → α) (hc : ∀ x y, N x y = N y x)
    (hf : ∀ j, f (j%(n+1)) = f j) (t : Term n) (j : ℕ)
    (h : expr n os j ∈ schedule t) :
    Cone.eval N f (code t) (position t (expr n os j)) = Cone.eval N f os j :=
  (lookup t _ _ _ h).trans (evaluated N f n hc hf os j)

def good (os : List Op) (i : ℕ) (v : Batch (n+1)) := Tilt.wordOK d (secret v.1)
  (wires (secret v.1) w (Circuit.inputs bits v.1 v.2.1) os v.2.2 i)
  (logic (Shared.Circuit.source bits) os i)

theorem output (t : Term n) (j : ℕ) (h : expr n os j ∈ schedule t) (v : Batch (n+1)) :
    good bits w d (code t) (position t (expr n os j)) v ↔ good bits w d os j v := by
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  have hh : ∀ j, Shared.Circuit.source bits (j%(n+1)) = Shared.Circuit.source bits j :=
    fun j => congrArg bits (Cone.reduce_mod j)
  have hf : ∀ j, Circuit.inputs bits v.1 v.2.1 (j%(n+1)) = Circuit.inputs bits v.1 v.2.1 j := by
    intro j
    simp only [Circuit.inputs,Shared.Circuit.source,Cone.reduce_mod]
  have hl := same os _ _ hc hh t j h
  have hm := same os _ _ (Layer.commute (withRing (secret v.1) v.2.2.1)
    v.2.2.2.1 w v.2.2.2.2) hf t j h
  simp only [Cone.eval_logic] at hl
  simp only [Cone.eval_wires (secret v.1) w (Circuit.inputs bits v.1 v.2.1) v.2.2] at hm
  rw [good,good,hl,hm]

theorem transfer (v : Batch (n+1)) (h : Tilt.failure bits w d (o::os) v) :
    Tilt.failure bits w d os v ∨ Tilt.failure bits w d (code T) v := by
  obtain ⟨i,hi,hn⟩ := h
  cases i with
  | succ i => exact .inl ⟨i,Nat.lt_of_succ_lt_succ hi,hn⟩
  | zero =>
    have hp := positive os o n
    have hx := output bits w d (o::os) T 0 ((self _).resolve_left hp.ne') v
    exact .inr ⟨_,slot_lt _ hp,fun hh => hn (hx.mp hh)⟩

theorem preceding (a : Op) (l : List Op) (hc : code T = a::l)
    (v : Batch (n+1)) (h : Tilt.failure bits w d l v) :
    Tilt.failure bits w d os v ∧ Tilt.failure bits w d (code T) v := by
  refine ⟨?_,by rw [hc];exact Rooted.begins bits w d l a v h⟩
  obtain ⟨i,hi,hn⟩ := h
  obtain ⟨j,hj,ht,he⟩ := earlier_slot os o i (n := n) (by rw [hc];exact Nat.succ_lt_succ hi)
  have hh := output bits w d os T j ht v
  rw [he,hc] at hh
  exact ⟨j,hj,fun hy => hn (hh.mpr hy)⟩
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
