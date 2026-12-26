module
public import FormalProof4FHE.TFHE.PBSConeFind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

theorem demand_succ (p : Op) (js : List ℕ) (j : ℕ) (h : j+1 ∈ js) :
    j ∈ demand p js := by
  have ht : j ∈ (js.filter (fun i => i != 0)).map Nat.pred :=
    List.mem_map.mpr ⟨j+1, List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩
  rw [demand]
  split
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
  exact ht

variable {α : Type} (N : α → α → α) (f : ℕ → α)
  (comm : ∀ x y, N x y = N y x) (n : ℕ) (hf : ∀ i, f (i%(n+1)) = f i)

def atIndex (r : Slice) (j : ℕ) := eval N f r.code (r.index j)

include comm in
theorem included (r : Slice) (p : Op) :
    atIndex N f (includeGate r p) 0 = N (atIndex N f r p.1) (atIndex N f r p.2) := by
  rw [includeGate]
  split
  next i hi => exact selected N f comm _ _ i hi
  rfl

theorem existing (r : Slice) (p : Op) (i : ℕ) :
    atIndex N f (includeGate r p) (i+1) = atIndex N f r i := by
  rw [includeGate]
  split <;> rfl

include comm hf in
theorem slice_eq (ps : List Op) (js : List ℕ) (i : ℕ) (h : i ∈ js) :
    atIndex N f (slice n ps js) i = eval N f ps i := by
  induction ps generalizing js i with
  | nil => exact hf i
  | cons p ps ih =>
    rw [slice]
    cases i with
    | zero =>
      simp only [h,↓reduceIte,included N f comm]
      have hm : p.1 ∈ demand p js ∧ p.2 ∈ demand p js := by simp [demand,h]
      rw [ih _ _ hm.1,ih _ _ hm.2]
      rfl
    | succ i =>
      have ht := ih (demand p js) i (demand_succ p js i h)
      split
      · rw [existing]; exact ht
      exact ht

def pair (n : ℕ) (os : List Op) (o : Op) := slice n os [o.1,o.2]
def code (n : ℕ) (os : List Op) (o : Op) := (pair n os o).code
def root (n : ℕ) (os : List Op) (o : Op) := rename (pair n os o) o

include comm hf in
theorem right_pair (os : List Op) (o : Op) :
    eval N f (code n os o) (root n os o).1 = eval N f os o.1 ∧
    eval N f (code n os o) (root n os o).2 = eval N f os o.2 :=
  ⟨slice_eq N f comm n hf os [o.1,o.2] _ List.mem_cons_self,
    slice_eq N f comm n hf os [o.1,o.2] _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
