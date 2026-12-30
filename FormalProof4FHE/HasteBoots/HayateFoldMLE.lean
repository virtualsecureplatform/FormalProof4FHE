module
public import FormalProof4FHE.HasteBoots.HayateFoldSampling
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
/-!
# Observing all rows at a shared multilinear point

One nonzero component of a difference vector witnesses the sampling
bound for a whole bundle. No independence between rows is required.
-/
namespace FormalProof4FHE.HasteBoots.HayateAffineFold
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {m : ℕ} {F I R : Type} [Field F] [Fintype I]
variable (index : I → Fin m → Bool)

def basis (bits : Fin m → Bool) : MvPolynomial (Fin m) F :=
  ∏ j, if bits j then X j else 1 - X j

def interpolate (v : I → F) :=
  ∑ i, C (v i) * basis (index i)

def observe (z : Fin m → F) : (I → R → F) →ₗ[F] (R → F) :=
  ∑ i, eval z (basis (index i)) • LinearMap.proj i

theorem component (v : I → R → F) (r : R) (z : Fin m → F) :
    observe index z v r = eval z (interpolate index (fun i => v i r)) := by
  simp [observe,interpolate,LinearMap.sum_apply,Finset.sum_apply,mul_comm]

theorem degree (v : I → F) : (interpolate index v).totalDegree ≤ m := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  suffices h : ∀ j : Fin m, (if index i j then X j else 1 - X j : MvPolynomial (Fin m) F).totalDegree ≤ 1 by
    simpa using (sum_le_sum (s := univ) (fun j _ => h j))
  intro j
  split
  · simp
  · exact (totalDegree_sub _ _).trans (by simp)

def corner (x : Fin m → Bool) : Fin m → F := fun j => if x j then 1 else 0

theorem at_corner (inj : Function.Injective index) (v : I → F) (i : I) :
    eval (corner (index i)) (interpolate index v) = v i := by
  unfold interpolate
  rw [map_sum,sum_eq_single i]
  · rw [map_mul,eval_C,show eval (corner (index i)) (basis (index i)) = (1:F) from ?_,mul_one]
    unfold basis
    rw [map_prod]
    apply prod_eq_one
    intro j _
    cases h : index i j <;> simp [corner,h]
  · intro b _ ne
    obtain ⟨j,diff⟩ := Function.ne_iff.mp (inj.ne ne)
    rw [map_mul,show eval (corner (index i)) (basis (index b)) = (0:F) from ?_,mul_zero]
    unfold basis
    rw [map_prod]
    apply prod_eq_zero (mem_univ j)
    cases h : index b j <;> cases g : index i j <;> simp_all [corner]
  · simp

variable [Fintype F]

theorem kernel (inj : Function.Injective index) :
    separates univ (observe (F := F) (R := R) index)
      (m * Fintype.card F ^ m / Fintype.card F) := by
  intro v ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hi
  let p := interpolate index (fun j => v j r)
  have nz : p ≠ 0 := by
    intro eq
    have h := at_corner index inj (fun j => v j r) i
    change eval _ p = _ at h
    rw [eq,map_zero] at h
    exact hr h.symm
  have sz := schwartz_zippel_totalDegree nz univ
  have pos : 0 < Fintype.card F := Fintype.card_pos
  rw [card_univ,div_le_div_iff₀ (by positivity) (by positivity)] at sz
  have raw : ((Fintype.piFinset fun _ : Fin m => (univ : Finset F)).filter
      fun z => eval z p = 0).card * Fintype.card F ≤ p.totalDegree * Fintype.card F ^ m := by
    exact_mod_cast sz
  apply (Nat.le_div_iff_mul_le pos).mpr
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (raw.trans
    (Nat.mul_le_mul_right _ (degree _ _)))
  intro z hz
  obtain ⟨_,eq⟩ := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hz
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_univ _,
    (component index v r z).symm.trans (congrFun eq r)⟩

end
end FormalProof4FHE.HasteBoots.HayateAffineFold
