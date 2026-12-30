module
public import FormalProof4FHE.HasteBoots.HayateDesignDeterminant
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-! Adapt a basis separately at each window and transfer divisibility back to a fixed basis. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype I] [DecidableEq I]

omit [DecidableEq I] [Fintype I] in
theorem adapted {W U : Submodule F V} (le : W ≤ U)
    (u : Basis I F U) :
    ∃ (v : Basis I F U) (S : Finset I), S.card = finrank F W ∧
      ∀ i ∈ S, (v i).val ∈ W := by
  let f := W.inclusion le
  let w := finBasis F W
  have li := w.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective le))
  have hs := (linearIndepOn_id_range_iff li.injective).mpr li
  let t := Basis.extend hs
  let e := t.indexEquiv u
  let j := fun i => e ⟨f (w i),Basis.subset_extend hs (Set.mem_range_self i)⟩
  have inj : Function.Injective j := fun i k eq =>
    li.injective (congrArg Subtype.val (e.injective eq))
  refine ⟨t.reindex e, univ.image j, by rw [card_image_of_injective _ inj,card_univ,
    Fintype.card_fin], ?_⟩
  intro i hi
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  rw [Basis.reindex_apply]
  simp only [j,Equiv.symm_apply_apply,t,Basis.extend_apply_self]
  exact (w k).property

def columns (L : I → V →ₗ[F] F[X]) (b : I → V) : Matrix I I F[X] :=
  Matrix.of fun i j => L j (b i)

omit [FiniteDimensional F V] in
theorem columns_dvd (L : I → V →ₗ[F] F[X]) (b : Basis I F V) (v : I → V) :
    (columns L b).det ∣ (columns L v).det := by
  let A := Matrix.of fun i j => C (b.repr (v i) j)
  have eq : columns L v = A * columns L b := by
    apply Matrix.ext
    intro i j
    simp only [columns,Matrix.of_apply,Matrix.mul_apply,A]
    simpa only [map_sum,map_smul,smul_eq_C_mul] using
      (congrArg (L j) (b.sum_repr (v i))).symm
  rw [eq,Matrix.det_mul]
  exact dvd_mul_left _ _

theorem window_factor (L : I → V →ₗ[F] F[X]) {U W : Submodule F V}
    (le : W ≤ U) (u : Basis I F U) (a : F)
    (vanish : ∀ v ∈ W, ∀ j, (L j v).eval a = 0) :
    (X - C a)^finrank F W ∣ (columns L (U.subtype ∘ u)).det := by
  obtain ⟨v,S,size,inside⟩ := adapted le u
  let R := fun j => (L j).comp U.subtype
  rw [← size]
  refine dvd_trans (det_root_multiplicity (columns R v) S a ?_) (columns_dvd R v u)
  exact fun i hi => vanish _ (inside i hi)

end
end FormalProof4FHE.HasteBoots.HayateDesign
