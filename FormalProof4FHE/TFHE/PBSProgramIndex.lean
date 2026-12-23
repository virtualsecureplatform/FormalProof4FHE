module
public import FormalProof4FHE.TFHE.PBSStarExamples
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
/-- External programs number primary wires from 0 to N-1, then
gate outputs in evaluation order from N upward. -/
def index (N k j : ℕ) := if j < N then k+j else N+k-1-j

def relative (N k : ℕ) (o : Op) : Op := (index N k o.1,index N k o.2)

/-- The internal instruction list is stored in reverse order. -/
def lower (N : ℕ) : List Op → List Op
  | [] => []
  | o::os => relative N os.length o :: lower N os

def legal (N : ℕ) : List Op → Prop
  | [] => True
  | o::os => (o.1 < N+os.length ∧ o.2 < N+os.length) ∧ legal N os

instance decLegal (N : ℕ) (os : List Op) : Decidable (legal N os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [legal]
    infer_instance

theorem length_lower (N : ℕ) (os : List Op) : (lower N os).length = os.length := by
  induction os <;> simp_all [lower]

theorem next (N k j : ℕ) (h : j < N+k) : index N (k+1) j = index N k j + 1 := by
  unfold index
  split <;> omega

theorem last (N k : ℕ) : index N (k+1) (N+k) = 0 := by
  unfold index
  split <;> omega

variable {α : Type} (N : ℕ) (gate : α → α → α) (input : ℕ → α)

def evaluate : List Op → ℕ → α
  | [] => input
  | o::os =>
    let p := evaluate os
    fun j => if j = N + os.length then gate (p o.1) (p o.2) else p j

theorem correct (os : List Op) (h : legal N os) (j : ℕ) (hj : j < N+os.length) :
    Cone.eval gate input (lower N os) (index N os.length j) = evaluate N gate input os j := by
  induction os generalizing j with
  | nil =>
    have hh : j < N := by simpa using hj
    simp [index,hh,lower,Cone.eval,evaluate]
  | cons o os ih =>
    rw [List.length_cons] at hj ⊢
    rw [lower,evaluate]
    by_cases he : j = N + os.length
    · subst j
      rw [last,Cone.eval,Shared.Circuit.push]
      simp only [relative,ih h.2 _ h.1.1,ih h.2 _ h.1.2,↓reduceIte]
    simp only [he,↓reduceIte]
    rw [next N _ _ (by omega),Cone.eval,Shared.Circuit.push]
    exact ih h.2 _ (by omega)
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
