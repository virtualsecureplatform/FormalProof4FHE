module
public import FormalProof4FHE.HasteBoots.HayateDesignCount

@[expose] public section
/-! Count cyclic window profiles via the reduced Wronskian over the base field. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {K N W r : ℕ} {g : F}

/-- Even a family with *at least* the prescribed losses has this cardinality bound. -/
theorem dominating (root : IsPrimitiveRoot g N) (kn : K ≤ N)
    (pos : 0 < r) (rk : r ≤ K) (width : r ≤ W + 1) (s : Fin N → ℕ) :
    ((spaces F (Fin K → F) r).filter fun U =>
      ∀ i, s i ≤ profile (first (N := N) g) (tailRows (W := W) g) U i).card *
      Fintype.card F ^ (∑ i, s i) ≤
      2 * r^(r*(K-r)) * Fintype.card F ^ (r*(K-r)) := by
  let T := (spaces F (Fin K → F) r).filter fun U =>
    ∀ i, s i ≤ profile (first (N := N) g) (tailRows (W := W) g) U i
  let b (U : ↥T) : Basis (Fin r) F U.val :=
    finBasisOfFinrankEq F _ (mem_filter.mp (mem_filter.mp U.property).1).2
  have d (U : ↥T) : divisor g s ∣ reduced g (U.val.subtype ∘ b U) := by
    refine dvd_trans ?_ (reduced_dvd root width (b U))
    exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ ((mem_filter.mp U.property).2 i)
  have count := subspace_count pos rk (inject_powers root kn)
    (U := fun U : ↥T => U.val) Subtype.val_injective b (divisor g s) (divisor_ne_zero g s) d
  rw [Fintype.card_coe, divisor_degree] at count
  exact count

theorem orbit_incidence (root : IsPrimitiveRoot g N) (kn : K ≤ N)
    (pos : 0 < r) (rk : r ≤ K) (width : r ≤ W + 1) :
    incidence (first (K := K) (N := N) g) (tailRows (W := W) g) r
      (2 * r^(r*(K-r)) * Fintype.card F ^ (r*(K-r))) := by
  intro s
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (dominating root kn pos rk width s)
  intro U h
  obtain ⟨hu, eq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hu, fun i => le_of_eq (congrFun eq.symm i)⟩


end
end FormalProof4FHE.HasteBoots.HayateDesign
