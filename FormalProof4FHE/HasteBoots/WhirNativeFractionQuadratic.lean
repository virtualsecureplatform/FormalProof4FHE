module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMixAttached

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionQuadratic
open WhirSharedSumcheck (State honest endpoints boolean horner fold)
open WhirGoldFour (K)
open Finset
noncomputable section

variable (a w : ℕ → K)

def low (n : ℕ) := ∑ i ∈ range n, a (2*i) * w (2*i)
def high (n : ℕ) :=
  ∑ i ∈ range n, (a (2*i+1)-a (2*i)) * (w (2*i+1)-w (2*i))

theorem lowStep (n : ℕ) :
    low a w (n+1) = a (2*n) * w (2*n) + low a w n := by
  rw [low,sum_range_succ,add_comm]
  rfl

theorem highStep (n : ℕ) :
    high a w (n+1) =
      (a (2*n+1)-a (2*n)) * (w (2*n+1)-w (2*n)) + high a w n := by
  rw [high,sum_range_succ,add_comm]
  rfl

/-- The state invariant makes the middle coefficient redundant. The
wire still emits all three terms in the registered order. -/
theorem middle (s : State K) (n : ℕ) (size : s.size = 2*n) (correct : s.Correct) :
    s.sigma - high s.row s.weight n - (low s.row s.weight n + low s.row s.weight n) =
      honest n s.row s.weight 1 := by
  have h := endpoints n s.row s.weight
  rw [← size,show WhirSharedSumcheck.dot s.size s.row s.weight = s.sigma from correct] at h
  change low s.row s.weight n + low s.row s.weight n + honest n s.row s.weight 1 +
    high s.row s.weight n = s.sigma at h
  rw [← h]
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionQuadratic
