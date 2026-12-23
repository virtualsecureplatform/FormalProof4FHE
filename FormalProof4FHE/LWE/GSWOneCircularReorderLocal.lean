import FormalProof4FHE.LWE.GSWOneCircularReorderConcentration

/-! # Removing the joint span of all restrictions of the encrypted message -/

open scoped BigOperators RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
open Prediction Summary

variable {n d r : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "P" => Equiv.Perm (Fin d)
local notation "V" => EuclideanSpace ℝ P

abbrev Pattern (n r : ℕ) := Fin r → Option (Fin n × Bool)

def agrees (a : Pattern n r) (y : Bits n) : Prop :=
  ∀ i, (a i).all (fun z ↦ y z.1 == z.2) = true

instance (a : Pattern n r) (y : Bits n) : Decidable (agrees a y) := by
  unfold agrees
  infer_instance

noncomputable def indicator (s : Bits n) (a : Pattern n r) : V :=
  WithLp.toLp 2 (fun π ↦ if agrees a (move e π s) then (1:ℝ) else 0)

noncomputable def localSpace (r : ℕ) (s : Bits n) :=
  Submodule.span ℝ (Set.range (indicator (r := r) e s))

theorem dimension_bound (s : Bits n) :
    Module.finrank ℝ (localSpace e r s) ≤ (n*2+1)^r := by
  refine (finrank_range_le_card (R := ℝ) (indicator (r := r) e s)).trans_eq ?_
  simp [Pattern]

theorem cancel (s : Bits n) (v : V) (a : Pattern n r) :
    ∑ π : P, (if agrees a (move e π s) then missing (localSpace e r s) v π else 0) = 0 := by
  let U := localSpace e r s
  let b : U := ⟨indicator e s a, Submodule.subset_span (Set.mem_range_self a)⟩
  have h : ⟪v - project U v, b.val⟫ = (0:ℝ) := by
    rw [inner_sub_left]
    have ht : ⟪project U v, b.val⟫ = ⟪v,b.val⟫ :=
      U.inner_orthogonalProjectionOnto_eq_of_mem_right b v
    rw [ht,sub_self]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  refine Eq.trans (Finset.sum_congr rfl fun π _ ↦ ?_) h
  change (if agrees a (move e π s) then missing U v π else 0) =
    (if agrees a (move e π s) then (1:ℝ) else 0) * star (v π - project U v π)
  split <;> simp [missing]


theorem cancel_at_most {m : ℕ} (hm : m ≤ r) (s : Bits n) (v : V)
    (idx : Fin m → Fin n) (b : Bits m) :
    ∑ π : P, (if move e π s ∘ idx = b then missing (localSpace e r s) v π else 0) = 0 := by
  let a : Pattern n r := fun i ↦
    if hi : i.val < m then some (idx ⟨i.val,hi⟩, b ⟨i.val,hi⟩) else none
  have he (y : Bits n) : agrees a y ↔ y ∘ idx = b := by
    constructor
    · intro h
      funext i
      simpa [a,i.isLt] using h (i.castLE hm)
    · intro h i
      by_cases hi : i.val < m
      · simpa [a,hi] using congrFun h ⟨i.val,hi⟩
      · simp [a,hi]
  simpa only [he] using cancel e s v a

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
