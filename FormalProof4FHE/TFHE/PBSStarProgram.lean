module
public import FormalProof4FHE.TFHE.PBSStarDetect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ}

/-- A block may consume any primary or the first gate's output.
Node zero names the shared output. -/
def node (n : ℕ) (os : List Op) (j : ℕ) : Fin (n+2) :=
  if os.length ≤ j then (Cross.source n os j).succ else 0

def names (n : ℕ) (os : List Op) (o : Op) : Edge (n+2) := canon (node n os o.1) (node n os o.2)

def graph (n : ℕ) : List Op → List (Edge (n+2))
  | [] => []
  | o::os => names n os o :: graph n os

def shape : List Op → Prop
  | [] => True
  | o::os => os.length ≤ o.1+1 ∧ os.length ≤ o.2+1 ∧ shape os

instance decShape (os : List Op) : Decidable (shape os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons p os ih =>
    rw [shape]
    infer_instance

def accepts (n : ℕ) (os : List Op) (o : Op) :=
  os ≠ [] ∧ os.length ≤ 1082 ∧ shape (o::os) ∧ (graph n (o::os)).Nodup ∧ names n os o ≠ (0,0)

instance decAccepts (n : ℕ) (os : List Op) (o : Op) : Decidable (accepts n os o) := by
  unfold accepts
  infer_instance

theorem sorted_graph (n : ℕ) (os : List Op) : sorted (graph n os).toFinset := by
  induction os with
  | nil => simp [sorted,graph]
  | cons o os ih =>
    intro e he
    rw [graph,List.toFinset_cons,Finset.mem_insert] at he
    rcases he with rfl|ht
    · unfold names canon
      split
      · assumption
      next h => exact le_of_not_ge h
    exact ih e ht

theorem length_graph (n : ℕ) (os : List Op) : (graph n os).length = os.length := by
  induction os <;> simp_all [graph]

def anchor : List Op → Op
  | [] => (0,0)
  | p::os => if os = [] then p else anchor os

theorem anchor_free (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
    (w : Sample) (os : List Op) (ho : os ≠ [])
    (hi : History.independent (prior s t input w os)) : pivot s t input w [] (anchor os) := by
  induction os with
  | nil => contradiction
  | cons p os ih =>
    rw [prior,History.independent] at hi
    rw [anchor]
    split
    next h =>
      subst os
      exact hi.1
    next h => exact ih h hi.2
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
