module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
/-! Multiplicity contributed by the vanishing rows of a folded Wronskian. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Polynomial
open scoped Classical

theorem det_dvd_from_rows {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (S : Finset I) (p : R)
    (h : ∀ i ∈ S, ∀ j, p ∣ M i j) : p^S.card ∣ M.det := by
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply Dvd.dvd.mul_left
  let T := univ.filter fun i => σ i ∈ S
  have eq : T.card = S.card := by
    have mapped : T.map σ.toEmbedding = S := by
      ext j
      simp [T]
    rw [← mapped, card_map]
  rw [← eq]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset T univ (fun i => M (σ i) i) (subset_univ _))
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun i hi => h (σ i) (mem_filter.mp hi).2 i

theorem det_root_multiplicity {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    (M : Matrix I I F[X]) (S : Finset I) (a : F)
    (h : ∀ i ∈ S, ∀ j, (M i j).eval a = 0) :
    (X - C a)^S.card ∣ M.det :=
  det_dvd_from_rows M S _ fun i hi j => dvd_iff_isRoot.mpr (h i hi j)

/-- Window points are distinct, so their multiplicities contribute jointly. -/
theorem det_window_product {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
    (M : Matrix I I F[X]) (T : Finset J) (a : J → F)
    (distinct : Set.InjOn a T) (S : J → Finset I)
    (h : ∀ x ∈ T, ∀ i ∈ S x, ∀ j, (M i j).eval (a x) = 0) :
    (∏ x ∈ T, (X - C (a x))^(S x).card) ∣ M.det := by
  apply Finset.prod_dvd_of_coprime
  · intro x hx y hy ne
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun eq => ne (distinct hx hy eq))).isUnit).pow
  · intro x hx
    exact det_root_multiplicity M (S x) (a x) (h x hx)

theorem det_window_count {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
    (M : Matrix I I F[X]) (T : Finset J) (a : J → F)
    (distinct : Set.InjOn a T) (S : J → Finset I) (nonzero : M.det ≠ 0)
    (h : ∀ x ∈ T, ∀ i ∈ S x, ∀ j, (M i j).eval (a x) = 0) :
    (∑ x ∈ T, (S x).card) ≤ M.det.natDegree := by
  have hb := natDegree_le_of_dvd (det_window_product M T a distinct S h) nonzero
  rw [natDegree_prod] at hb
  · simpa [natDegree_pow] using hb
  · intro x _
    exact pow_ne_zero _ (X_sub_C_ne_zero _)

end FormalProof4FHE.HasteBoots.HayateDesign
