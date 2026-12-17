module
public import FormalProof4FHE.HasteBoots.MatrixQuerySplit

@[expose] public section

namespace FormalProof4FHE.HasteBoots.MatrixQuerySplit
open Matrix FlatMatrixFold

variable {F Lane : Type} [Semiring F] [Fintype Lane] [DecidableEq Lane]

/-- Each low block uses the same transposed lane weights. Finish with the original
high query in increasing block order. No matrices need to commute. -/
theorem foldAll_eq_block_dots (low high : List (MatrixFold.Pair (F := F) (Lane := Lane)))
    (table : Fin (2 ^ (low ++ high).length) → Lane → F) :
    foldAll (low ++ high) table =
      foldAll high (fun block lane =>
        ∑ cell, ∑ input, weights low cell lane input *
          table (join low high (cell, block)) input) := by
  let row := fun block => ∑ cell, weights low cell *ᵥ table (join low high (cell, block))
  have expand : (fun block lane => ∑ cell, ∑ input, weights low cell lane input *
      table (join low high (cell, block)) input) = row := by
    funext block lane
    simp only [row, Finset.sum_apply, mulVec, dotProduct]
  rw [expand, foldAll_eq_split, foldAll_eq_weighted]
  simp only [row, matrixEvaluation, Matrix.mulVec_sum, Matrix.mulVec_mulVec]

end FormalProof4FHE.HasteBoots.MatrixQuerySplit
