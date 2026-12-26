module
public import FormalProof4FHE.TFHE.PBSChronologyAvailable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
/-- Undo a relative register address. Primary indices include the
modular convention of the internal evaluator. -/
def number (n : ℕ) : ℕ → ℕ → ℕ
  | 0,j => j%(n+1)
  | k+1,0 => n+1+k
  | k+1,j+1 => number n k j

theorem below (n k j : ℕ) : number n k j < n+1+k := by
  induction k generalizing j with
  | zero => exact Nat.mod_lt j (by omega)
  | succ k ih =>
    cases j with
    | zero => rw [number];omega
    | succ j => exact Nat.lt_succ_of_lt (ih j)

theorem inverse (n k j : ℕ) (h : j < n+1+k) : Program.index (n+1) k (number n k j) = j := by
  induction k generalizing j with
  | zero =>
    rw [number,Nat.mod_eq_of_lt h]
    simp [Program.index,show j < n+1 from h]
  | succ k ih =>
    cases j with
    | zero => rw [number,Program.last]
    | succ j => rw [number,Program.next _ _ _ (below _ _ _),ih _ (by omega)]

def edge (n k : ℕ) (o : Op) : Op := ordered (number n k o.1,number n k o.2)

def graph (n : ℕ) : List Op → List Op
  | [] => []
  | o::os => edge n os.length o :: graph n os

theorem edge_ok (n k : ℕ) (o : Op) :
    (edge n k o).2 ≤ (edge n k o).1 ∧ (edge n k o).1 < n+1+k := by
  have h₁ := below n k o.1
  have h₂ := below n k o.2
  simp only [edge,ordered]
  split <;> simp only [Prod.fst_swap,Prod.snd_swap] <;> omega

theorem graph_ok (n : ℕ) (os : List Op) :
    ∀ p ∈ graph n os, p.2 ≤ p.1 ∧ p.1 + 1 < n+1+os.length := by
  induction os with
  | nil => simp [graph]
  | cons o os ih =>
    intro p h
    rw [graph,List.mem_cons] at h
    rw [List.length_cons]
    rcases h with rfl|h
    · exact ⟨(edge_ok _ _ _).1,Nat.succ_lt_succ (edge_ok _ _ _).2⟩
    exact ⟨(ih p h).1,Nat.lt_succ_of_lt (ih p h).2⟩

theorem graph_length (n : ℕ) (os : List Op) : (graph n os).length = os.length := by
  induction os <;> simp_all [graph]
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
