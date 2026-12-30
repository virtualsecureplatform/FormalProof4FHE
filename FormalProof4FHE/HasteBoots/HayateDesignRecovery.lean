module
public import FormalProof4FHE.HasteBoots.HayateDesignCoordinates

@[expose] public section
/-! Recover a subspace from its maximal minors up to common nonzero scaling. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}


theorem normalized_equal {v w : Fin r → Fin K → F} {p : Fin r → Fin K}
    {a b : F} (ha : a ≠ 0) (hp : minor v p ≠ 0)
    (same : ∀ q, a * minor v q = b * minor w q) :
    normalizeRows v p = normalizeRows w p := by
  have nz : b * minor w p ≠ 0 := (same p) ▸ mul_ne_zero ha hp
  have hw := (mul_ne_zero_iff.mp nz).2
  funext i j
  apply mul_right_cancel₀ nz
  calc
    _ = a * (normalizeRows v p i j * minor v p) := by rw [← same,mul_left_comm]
    _ = _ := by rw [normalized_entry hp,same,mul_left_comm,normalized_entry hw]

theorem transform_mem {v : Fin r → Fin K → F} (U : Submodule F (Fin K → F))
    (hv : ∀ i, v i ∈ U) (B : Matrix (Fin r) (Fin r) F) (i : Fin r) :
    rowTransform B v i ∈ U := by
  have row : rowTransform B v i = ∑ j, B i j • v j := by
    funext k
    simp [rowTransform,Matrix.mul_apply,Finset.sum_apply]
  rw [row]
  exact U.sum_mem fun j _ => U.smul_mem _ (hv j)

theorem recover_subspace {U V : Submodule F (Fin K → F)}
    (x : Basis (Fin r) F U) (y : Basis (Fin r) F V)
    {a b : F} (ha : a ≠ 0)
    (same : ∀ p, a * minor (U.subtype ∘ x) p = b * minor (V.subtype ∘ y) p) :
    U = V := by
  let v := U.subtype ∘ x
  let w := V.subtype ∘ y
  obtain ⟨p,hp⟩ := has_minor (x.linearIndependent.map' U.subtype (Submodule.ker_subtype _))
  have eq := normalized_equal ha hp same
  let A := pivotMatrix v p
  have h : rowTransform A (normalizeRows w p) = v := by
    rw [← eq]
    have mat : A * (A⁻¹ * Matrix.of v) = Matrix.of v := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hp.isUnit,Matrix.one_mul]
    exact congrArg (fun B => fun i j => B i j) mat
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [finrank_eq_card_basis x,finrank_eq_card_basis y])
  intro z hz
  have sub (i) : v i ∈ V := by
    rw [← h]
    exact transform_mem V (fun j => transform_mem V (fun k => (y k).property) _ j) A i
  have key := congrArg U.subtype (x.sum_repr ⟨z,hz⟩)
  rw [map_sum] at key
  change U.subtype ⟨z,hz⟩ ∈ V
  rw [← key]
  exact V.sum_mem fun i _ => by rw [map_smul]; exact V.smul_mem _ (sub i)

end
end FormalProof4FHE.HasteBoots.HayateDesign
