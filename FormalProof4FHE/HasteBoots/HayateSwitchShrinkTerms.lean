module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkKeep

@[expose] public section
/-! Prefix invariant for the tensor loop. Draining keeps exactly the low coordinates. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (q : Work)
variable (i j : ℕ)

def t := q.heap.tensor i
def factor := (q.t i).get (q.m+j)
def linear := q.factor i j false + q.z j * (q.factor i j true - q.factor i j false)

def reduced : Term :=
  {q.t i with scale := (q.t i).scale * ∏ l ∈ range j, q.linear i l, len := q.m}

def doneTerms : Heap :=
  {q.geometric with tensor := fun l => if l < i then q.reduced l q.d else q.t l}

def contracting := (q.doneTerms i).update i (q.reduced i j)

theorem next_term : (q.doneTerms i).tensor i = q.t i := by simp [doneTerms]

theorem retain_eq : (q.doneTerms i).retain i q.m = q.contracting i 0 := by
  simp [Heap.retain,contracting,reduced,next_term]

theorem next_factor :
    (q.contracting i j).scaleTensor i (q.linear i j) = q.contracting i (j+1) := by
  simp [Heap.scaleTensor,contracting,Heap.update,reduced,prod_range_succ,mul_assoc]

theorem final_term : q.contracting i q.d = q.doneTerms (i+1) := by
  dsimp only [contracting,Heap.update,doneTerms]
  congr 1
  funext l
  by_cases h : l = i
  · subst l
    simp
  · simp [Function.update_of_ne h,show l < i+1 ↔ l < i by omega]

def termStart := q.termLoop (q.doneTerms i) i
def termNext := q.termLoop (q.doneTerms i) (i+1) 34 [(85,.present (tRef i))]

def termDrain := q.termLoop (q.contracting i 0) (i+1) 42
  [(89,tRef i),(92,.iter q.d (weight q.z) 0),(94,.iter q.d (fun l => factors (q.factor i l)) 0)]

def item : V := .pair (weight q.z j) (factors (q.factor i j))

def termAt (pc : ℕ := 48) (extra : Live Data := []) :=
  q.termLoop (q.contracting i j) (i+1) pc
    ([(89,tRef i),(98,.iter q.d (q.item i) j)] ++ extra)

def termTake := q.termLoop (q.contracting i j) (i+1) 51
  [(89,tRef i),(98,.iter q.d (q.item i) (j+1)),(99,.present (q.item i j))]

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
