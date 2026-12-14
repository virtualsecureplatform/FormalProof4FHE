import FormalProof4FHE.HasteBoots.LiftWhirAndGkr

/-! Numerical screen for BEEP Theorem 3.4 at the unmasked Role-0 dimensions.
This checks the RHS for one pair of words. Applying the theorem requires
list decodability, the zero-evader bound, and a link to the protocol's draws.
In particular, this calculation does not instantiate multi-root LiftWHIR. -/

namespace FormalProof4FHE.HasteBoots.BeepBudget

open LiftWhirAndGkr WhirParameters

def scalarSampling (samples : ℕ) (threshold : ℚ) : ℚ :=
  let q : ℚ := goldExt4Size
  let n : ℚ := 2 ^ (18 + 2 : ℕ)
  let radius := 1 - round7AgreementUpper 2
  let evader := (((2 : ℚ) ^ 18 - 1) / q) ^ samples
  (q * bjListSize 18 2) ^ 3 * evader /
    (threshold * (threshold - 1) * (threshold - radius * n - 1))

/-- At this threshold the sampling bound for two points is vacuous.
Three points give room for both sampling and a fresh uniform scalar fold. -/
theorem three_samples :
    (1 - round7AgreementUpper 2) * 2 ^ (18 + 2 : ℕ) + 2 ≤ (2 : ℚ) ^ 104 ∧
    1 < scalarSampling 2 (2 ^ 104) ∧
    scalarSampling 3 (2 ^ 104) + (2 : ℚ) ^ 104 / goldExt4Size ≤ 1 / 2 ^ 149 := by
  norm_num [scalarSampling, round7AgreementUpper, goldExt4Size, goldilocksPrime, bjListSize]

#print axioms three_samples

end FormalProof4FHE.HasteBoots.BeepBudget
