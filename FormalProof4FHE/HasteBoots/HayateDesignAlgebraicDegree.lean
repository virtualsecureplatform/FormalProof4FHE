module
public import FormalProof4FHE.HasteBoots.HayateDesignGrowth
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section
/-! A homogeneous degree bound using only dimensions of polynomial spaces. Integral elements over a polynomial ring have at most r^m independent powers in this setting. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module MvPolynomial
open scoped Classical
noncomputable section



theorem independent_powers {A B : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Algebra A B] [IsTorsionFree A B]
    {z : B} (hz : IsIntegral A z) :
    LinearIndependent A (fun i : Fin (minpoly A z).natDegree => z^i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let p := ∑ j, Polynomial.C (c j) * Polynomial.X ^ j.val
  have ev : Polynomial.aeval z p = 0 := by
    simpa only [p,map_sum,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      Algebra.smul_def] using hc
  have lower : p.degree < (minpoly A z).degree := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hz)]
    exact Polynomial.degree_sum_fin_lt _
  have zero := Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd hz ev) lower
  have coeff := congrArg (fun q : Polynomial A => q.coeff i.val) zero
  simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using coeff

variable {σ τ F : Type} [Fintype σ] [Fintype τ] [Field F]
    {x : σ → MvPolynomial τ F} {z : MvPolynomial τ F} {r m : ℕ}

theorem degree_bound (cσ : Fintype.card σ = m+1) (cτ : Fintype.card τ = m+1)
    (alg : AlgebraicIndependent F x) (hx : ∀ i, (x i).IsHomogeneous r)
    (hz : z.IsHomogeneous r) (integral : IsIntegral (Algebra.adjoin F (Set.range x)) z) :
    (minpoly (Algebra.adjoin F (Set.range x)) z).natDegree ≤ r^m := by
  let A := Algebra.adjoin F (Set.range x)
  let d := (minpoly A z).natDegree
  have closed : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv alg.aevalEquiv.toRingEquiv
  have powers := independent_powers integral
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card σ by omega)
  have nz : x j ≠ 0 := alg.ne_zero j
  apply compare_growth
  intro n
  let U := homogeneousSubmodule σ F n
  let W := homogeneousSubmodule τ F (r*(n+d))
  let T : (Fin d → U) →ₗ[F] MvPolynomial τ F :=
    { toFun := fun h => ∑ i, aeval x (h i).val * (x j)^(d-i.val) * z^i.val
      map_add' := fun a b => by simp [add_mul,sum_add_distrib]
      map_smul' := fun c h => by simp [smul_sum] }
  have mem (h : Fin d → U) : T h ∈ W := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have hom : (aeval x (h i).val).IsHomogeneous (r*n) := by
      rw [aeval_def]
      exact IsHomogeneous.eval₂ (h i).property _ _ (fun _ => isHomogeneous_C _ _) hx
    have eq : r*n + r*(d-i.val) + r*i.val = r*(n+d) := by
      rw [← mul_add,← mul_add,add_assoc,Nat.sub_add_cancel i.isLt.le]
    exact eq ▸ (hom.mul ((hx j).pow _)).mul (hz.pow _)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro h hh
    let c := fun i : Fin d => alg.aevalEquiv (h i).val *
      (alg.aevalEquiv (X j))^(d-i.val)
    have van : ∑ i : Fin d, c i • z^i.val = 0 := by
      change ∑ i : Fin d, (c i).val * z^i.val = 0
      simp only [c,Subalgebra.coe_mul,
        Subalgebra.coe_pow,alg.aevalEquiv_apply_coe,aeval_X]
      exact hh
    funext i
    have ci := Fintype.linearIndependent_iff.mp powers c van i
    have zc := congrArg Subtype.val ci
    simp only [c,Subalgebra.coe_mul,Subalgebra.coe_pow,alg.aevalEquiv_apply_coe,
      aeval_X,Subalgebra.coe_zero] at zc
    apply Subtype.ext
    exact alg (show aeval x (h i).val = aeval x 0 from
      (mul_eq_zero.mp zc).resolve_right (pow_ne_zero _ nz) |>.trans (map_zero _).symm)
  have finU : Module.Finite F U := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have finW : Module.Finite F W := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have dim := LinearMap.finrank_le_finrank_of_injective (f := T.codRestrict W mem)
    (fun a b h => inj (congrArg Subtype.val h))
  rw [finrank_pi_fintype] at dim
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,U,W,
    homogeneous_rank cσ,homogeneous_rank cτ] using dim

end
end FormalProof4FHE.HasteBoots.HayateDesign
