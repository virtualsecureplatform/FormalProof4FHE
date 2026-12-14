import BEEP.Scalar.Theorem
import FormalProof4FHE.HasteBoots.LiftWhirAndGkr

/-!
Direct application of BEEP 3.4 for one pair of words. The final summand budgets
a subsequent uniform scalar challenge. The code and evader hypotheses remain
explicit, as does the distinction between this experiment and the native
two-round, multi-row DEEP transcript.

After building FormalProof4FHE.HasteBoots.LiftWhirAndGkr, run from the repository root
inside scripts/in-container lake env bash with the project Mathlib:

    set -e
    scratch=$(mktemp -d)
    cp -r vendor/BEEP/lean/BEEP "$scratch/"
    export LEAN_PATH="$scratch:$LEAN_PATH"
    for unit in Defs Proof Theorem; do
      file="$scratch/BEEP/Scalar/$unit"
      lean --root="$scratch" -o "$file.olean" "$file.lean"
    done
    lean interop/beep/RoleZero.lean
-/

namespace FormalProof4FHE.HasteBoots.BeepBudget

open Classical Finset
open FormalProof4FHE.HasteBoots.WhirParameters
open FormalProof4FHE.HasteBoots.LiftWhirAndGkr

theorem roleZeroPair {F ι Z : Type} [Field F] [Fintype F] [Fintype ι] [Fintype Z] [Nonempty Z]
    (R : BEEP.Scalar.Setup F ι Z) (u v : ι → F)
    (hq : Fintype.card F = goldExt4Size) (hn : Fintype.card ι = 2 ^ 20)
    (hL : ∀ w : ι → F, (R.codewords.filter fun c =>
      ((univ.filter fun i => c i ≠ w i).card : ℝ) ≤ 21 / 40 * Fintype.card ι).card ≤ bjListSize 18 2)
    (he : R.IsErrorBound ((((2 : ℝ) ^ 18 - 1) / goldExt4Size) ^ 3)) :
    ((univ.filter fun z : Z =>
      2 ^ 104 ≤ R.maxHits u v ⌈(1 - (21 : ℝ) / 40) * Fintype.card ι⌉₊ z).card : ℝ) /
      Fintype.card Z + (2 : ℝ) ^ 104 / goldExt4Size ≤ 1 / 2 ^ 149 := by
  have h := R.main_thm_delta u v (δ := (21 : ℝ) / 40) (by norm_num)
    (bjListSize 18 2) (2 ^ 104) hL he (by rw [hn]; norm_num)
  apply le_trans (add_le_add h le_rfl)
  rw [hq, hn]
  norm_num [bjListSize, goldExt4Size, goldilocksPrime]

#print axioms roleZeroPair

end FormalProof4FHE.HasteBoots.BeepBudget
