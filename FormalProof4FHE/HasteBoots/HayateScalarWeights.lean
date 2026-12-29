module
public import FormalProof4FHE.HasteBoots.HayateScalarQuery

@[expose] public section
/-!
# The scalar query on basis rows

A query on a full lifted table also gives a scalar query on
each physical block. Here the first d scalar coordinates determine
the low matrices, including the three lane bits.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarWeights

open HayateGoldSix (K)
open HayateAtomic (F)
open HayateBase (up)
open HayateDeferredWeights (point coefficient atWord unit view)
open HayateDeferredBytes (Question)
open HayateScalarMatrix (vector)
open HayateScalarQuery (Broadcast cube pack evaluation)
open HayatePullback (lane)
open HayateOpening (weights)
open HayateProductLayer (dot_read)
open WhirSharedSumcheck (folds dot)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

variable {q : Question} {xs : List K} {d : ℕ}

theorem prefix_query (h : Broadcast q xs) (min : 4 ≤ d) :
    Broadcast q (xs.take d) := by
  obtain ⟨l,x,t,h₁,rfl,h₂,h₃⟩ := h
  refine ⟨l,x,t.take (d-4),h₁,?_,h₂,HayateScalarQuery.take h₃ _⟩
  rw [List.take_append,List.take_of_length_le (show l.length ≤ d by omega),h₁,show d-3 = d-4+1 by omega,
    List.take_succ_cons]

theorem prefix_eval (h : Broadcast q xs) (min : 4 ≤ d) (bound : d ≤ xs.length)
    (a : Fin (2^d) → F) :
    (point q (d-3) 0).fold (view d (d-3) false a) =
      vector (folds (xs.take d) (fun i => up (atWord a i)) 0) := by
  have step := evaluation (prefix_query h min) (atWord a)
  rw [List.length_take,min_eq_left bound] at step
  exact step

theorem impulse (xs : List K) (i : ℕ) (hi : i < 2^xs.length) :
    folds xs (fun j => up (atWord (unit xs.length i) j)) 0 = weights xs i := by
  rw [← dot_read,dot,Finset.sum_eq_single i]
  · simp [atWord,unit,hi]
  · intro j hj ne
    simp [atWord,unit,Finset.mem_range.mp hj,Ne.symm ne]
  intro h
  exact False.elim (h (Finset.mem_range.mpr hi))

theorem low (h : Broadcast q xs) (min : 4 ≤ d) (bound : d ≤ xs.length)
    (l : Fin 8) (i : ℕ) (hi : i < 2^d) :
    coefficient d (d-3) false q l i = lane (weights (xs.take d) i) l := by
  have size : (xs.take d).length = d := by simp [bound]
  have only := impulse (xs.take d) i (by rw [size]; exact hi)
  rw [size] at only
  rw [coefficient,prefix_eval h min bound,only,HayateScalarMatrix.projected]

end
end FormalProof4FHE.HasteBoots.HayateScalarWeights
