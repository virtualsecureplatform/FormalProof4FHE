module
public import FormalProof4FHE.TFHE.PBSConeExample
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

def compress (n : ℕ) : List Op → Slice
  | [] => ⟨[],fun i => i % (n+1)⟩
  | p::ps => includeGate (compress n ps) p

def distinct (n : ℕ) (os : List Op) := (compress n os).code

theorem compressed {α : Type} (N : α → α → α) (f : ℕ → α)
    (comm : ∀ x y, N x y = N y x) (n : ℕ) (hf : ∀ i, f (i%(n+1)) = f i)
    (ps : List Op) (i : ℕ) :
    eval N f (distinct n ps) ((compress n ps).index i) = eval N f ps i := by
  change atIndex N f (compress n ps) i = _
  induction ps generalizing i with
  | nil => exact hf i
  | cons p ps ih =>
    rw [compress]
    cases i with
    | zero =>
      rw [included N f comm,ih,ih]
      rfl
    | succ i =>
      rw [existing,ih]
      rfl

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (v : Batch (n+1))

theorem accurate_eq (os : List Op) (i : ℕ) :
    Layer.accurate bits t v (distinct n os) ((compress n os).index i) ↔
      Layer.accurate bits t v os i := by
  have hc : ∀ a b, Gate.nand.truth a b = Gate.nand.truth b a :=
    fun a b => by simp [Gate.truth,Bool.and_comm]
  have hh : ∀ j, Shared.Circuit.source bits (j%(n+1)) = Shared.Circuit.source bits j :=
    fun j => congrArg bits (reduce_mod j)
  have hf : ∀ j, Circuit.inputs bits v.1 v.2.1 (j%(n+1)) = Circuit.inputs bits v.1 v.2.1 j := by
    intro j
    simp only [Circuit.inputs,Shared.Circuit.source,reduce_mod]
  have hl := compressed _ _ hc n hh os i
  have hm := compressed _ _ (Layer.commute (withRing (secret v.1) v.2.2.1)
    v.2.2.2.1 t v.2.2.2.2) n hf os i
  simp only [eval_logic] at hl
  simp only [eval_wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2] at hm
  rw [Layer.accurate,Layer.accurate,Aggregate.good,Aggregate.good,hl,hm]

theorem ok_step (os : List Op) (o : Op) (h : ¬ Layer.missed bits t v (o::os)) :
    ¬ Layer.missed bits t v os ∧ Layer.accurate bits t v os o.1 ∧
    Layer.accurate bits t v os o.2 ∧ Layer.accurate bits t v (o::os) 0 := by
  simpa only [Layer.missed,not_or,not_not] using h

theorem hit (os : List Op) (o : Op) (i : ℕ) (h : find os o = some i)
    (hgood : ¬ Layer.missed bits t v os) :
    Layer.accurate bits t v os o.1 ∧ Layer.accurate bits t v os o.2 ∧
      Layer.accurate bits t v os i := by
  induction os generalizing i o with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨hp,hl,hr,ht⟩ := ok_step bits t v _ _ hgood
    obtain ⟨a,b⟩ := o
    cases a with
    | zero => contradiction
    | succ a =>
      cases b with
      | zero => contradiction
      | succ b =>
        rw [find] at h
        split at h
        next he =>
          cases h
          rcases he with rfl|rfl
          · exact ⟨hl,hr,ht⟩
          exact ⟨hr,hl,ht⟩
        next =>
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
          exact ih (a,b) j hj hp

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
