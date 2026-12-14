module
public import FormalProof4FHE.HasteBoots.PackedZeroEquality
public import FormalProof4FHE.HasteBoots.PackedZeroFirst

@[expose] public section

namespace FormalProof4FHE.HasteBoots.DeferredProver
open PackedZeroEquality

variable {F : Type} [Field F] {n k : ℕ}

/-- One multiplication suffices for the two children of a partial EQ product. -/
theorem expand (v r : F) : (v - v * r, v * r) = ((1 - r) * v, r * v) := by
  ext <;> ring

/-- The lower bits of a suffix select one factor, the upper bits the other. -/
noncomputable def splitEq (cut : ℕ) (point : Fin n → F) (cell : Cell n) : F :=
  let weight := fun i => if cell i = 0 then 1 - point i else point i
  (∏ i : Fin n with i.val < cut, weight i) *
    ∏ i : Fin n with ¬ i.val < cut, weight i

theorem splitEq_exact (cut : ℕ) (point : Fin n → F) :
    splitEq cut point = equality point := by
  funext cell
  rw [equality_prod]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

theorem mixed_exact (cut : ℕ) (points : Fin k → Fin n → F)
    (mix : Fin k → Fin k → F) :
    PackedZeroFirst.mixedEquality mix (fun i => splitEq cut (points i)) =
      PackedZeroFirst.mixedEquality mix (fun i => equality (points i)) := by
  simp only [splitEq_exact]

/-- Row-major evaluation followed by transposition produces stage-major
claims, even after adding the stage-major masks. The weights can be any
ordered subfamily, including the empty set of missing stages. -/
theorem cross_claims {E : Type} [Field E] [Algebra F E] {r s : ℕ}
    (rows : Fin r → Fin n → F) (weights : Fin s → Fin n → E)
    (mask : Fin s → Fin r → E) :
    let batched := fun i => ∑ j, fun a => weights a j * algebraMap F E (rows i j)
    (fun a i => batched i a + mask a i) =
      (fun a i => (∑ j, weights a j * algebraMap F E (rows i j)) + mask a i) := by
  funext a i
  simp only [Finset.sum_apply]

end FormalProof4FHE.HasteBoots.DeferredProver
