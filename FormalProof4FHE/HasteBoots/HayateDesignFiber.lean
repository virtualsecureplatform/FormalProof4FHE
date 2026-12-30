module
public import FormalProof4FHE.HasteBoots.HayateDesignSpecialize
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
/-! A fiber of the Wronskian coefficient map contains at most r^(r(k-r)) distinct vectors of maximal minors. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module MvPolynomial
open scoped Classical
noncomputable section

variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {K r : ℕ}
variable {I : Type} [Fintype I]

theorem separate_minors [Infinite F] (v : I → Fin r → Fin K → F)
    (inj : Function.Injective (fun i => minor (v i))) :
    ∃ c, Function.Injective (fun i => combination (RingHom.id F) c (v i)) := by
  let Z := fun i => ∑ p, X p * C (minor (v i) p)
  let pairs := (univ : Finset (I × I)).filter fun ij => ij.1 ≠ ij.2
  have nz : ∏ ij ∈ pairs, (Z ij.1 - Z ij.2) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    rintro ⟨i,j⟩ hij
    intro h
    apply (mem_filter.mp hij).2
    apply inj
    funext p
    have eq := congrArg (eval (fun q => if p = q then (1 : F) else 0)) (sub_eq_zero.mp h)
    simpa [Z,ite_mul] using eq
  by_contra! none
  apply nz
  apply MvPolynomial.funext
  intro c
  rw [map_prod,map_zero]
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp (none c)
  apply prod_eq_zero (mem_filter.mpr ⟨mem_univ (i,j),ne⟩)
  rw [map_sub,sub_eq_zero]
  simpa [Z,combination] using eq

theorem fiber_bound [IsAlgClosed F] [Infinite F] {g : F} (pos : 0 < r) (rk : r ≤ K)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    (v : I → Fin r → Fin K → F) (distinct : Function.Injective (fun i => minor (v i)))
    (w : Slot K r → F) (same : ∀ i, coordinate g (v i) = w) :
    Fintype.card I ≤ r^(r*(K-r)) := by
  let e : Split K r := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨c,hc⟩ := separate_minors v distinct
  obtain ⟨P,monic,deg,h⟩ := global_relation e pos inj c
  let f := eval₂Hom (RingHom.id F) w
  have ne := (monic.map f).ne_zero
  rw [← card_univ]
  refine (card_le_card_of_injOn _ ?_ hc.injOn).trans
    ((Multiset.toFinset_card_le (P.map f).roots).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans deg)))
  intro i _
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ne).mpr
  rw [Polynomial.IsRoot,Polynomial.eval_map]
  have ev := h (v i)
  unfold specialize at ev
  rw [RingHom.id_apply,same] at ev
  exact ev

theorem scaled_fiber {g : F} (pos : 0 < r) (rk : r ≤ K)
    (inj : Function.Injective (fun d : Fin K => g ^ d.val))
    (v : I → Fin r → Fin K → F) (a : I → F)
    (distinct : Function.Injective (fun i p => a i * minor (v i) p))
    (w : Slot K r → F) (same : ∀ i n, a i * coordinate g (v i) n = w n) :
    Fintype.card I ≤ r^(r*(K-r)) := by
  let L := AlgebraicClosure F
  let f := algebraMap F L
  choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (f (a i)) pos
  let u := fun i j k => t i * f (v i j k)
  have scaled i p : minor (u i) p = f (a i * minor (v i) p) := by
    unfold u
    rw [minor_scale,ht,map_mul,map_minor]
  have hi : Function.Injective (fun d : Fin K => (f g)^d.val) := by
    intro i j h
    apply inj
    apply f.injective
    simpa only [map_pow] using h
  apply fiber_bound pos rk hi u _ (fun n => f (w n))
  · intro i
    funext n
    unfold u
    rw [factor_coordinate _ _ _ _ (minor_scale (t i) (fun j k => f (v i j k))),ht,
      ← map_coordinate,← map_mul,same]
  · intro i j eq
    apply distinct
    funext p
    apply f.injective
    rw [← scaled,← scaled]
    exact congrFun eq p

end
end FormalProof4FHE.HasteBoots.HayateDesign
