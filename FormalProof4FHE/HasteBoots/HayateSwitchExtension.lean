module
public import FormalProof4FHE.HasteBoots.HayateSwitchRows

@[expose] public section
/-! Base-field coding of extension lanes, including simultaneous agreement on every row and coordinate. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {B E R D : Type} [Field B] [Field E] [Algebra B E] {k n w A L : ℕ}
variable (g : B) (a : Fin n → Fin w → B) (i : Fin n)

def lifted : (Fin k → E) →ₗ[E] E :=
  projected (algebraMap B E g) (fun j u => algebraMap B E (a j u)) i

theorem row_coord (x : B) (π : E →ₗ[B] B) (v : Fin k → E) :
    π (row Fin.val (algebraMap B E x) v) = row Fin.val x (fun j => π (v j)) := by
  rw [row_apply,row_apply,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem lifted_coord (π : E →ₗ[B] B) (v : Fin k → E) :
    π (lifted g a i v) = projected g a i (fun j => π (v j)) := by
  simp only [lifted,projected,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,← map_pow,map_add,map_sum,row_coord]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro u _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,row_coord]

theorem lifted_base (v : Fin k → B) :
    lifted g a i (fun j => algebraMap B E (v j)) = algebraMap B E (projected g a i v) := by
  simp [lifted,projected,row_apply,LinearMap.sum_apply]
  exact sum_congr rfl fun _ _ => Algebra.smul_def _ _

variable [Fintype B] [Fintype R] [Fintype D]

def coords (b : Basis D B E) (v : Fin k → R → E) (rd : R × D) (j : Fin k) :=
  b.equivFun (v j rd.1) rd.2

omit [Fintype R] [Fintype B] in
theorem coords_inj (b : Basis D B E) :
    Function.Injective (coords (k := k) (R := R) b) := by
  intro v v' h
  funext j r
  apply b.equivFun.injective
  exact funext fun d => congrFun (congrFun h (r,d)) j

theorem lift_lists (b : Basis D B E)
    (small : lists univ (fun i => projected (k := k) g a i) A L)
    (room : (L+1)*(L+1) ≤ Fintype.card B) :
    lists univ (fun i => bundle (R := R) (lifted (k := k) (E := E) g a) i) A L := by
  intro y s hits
  have count := rows (J := R × D) (projected g a) small room
    (fun i rd => b.equivFun (y i rd.1) rd.2) (s.image (coords b)) (by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      refine (hits v hv).trans (card_le_card ?_)
      intro i hi
      obtain ⟨mem,eq⟩ := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hi
      refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem,?_⟩
      funext rd
      rw [← eq]
      exact (lifted_coord g a i ((LinearMap.proj rd.2).comp b.equivFun.toLinearMap)
        (fun j => v j rd.1)).symm)
  rwa [card_image_of_injective _ (coords_inj b)] at count


end
end FormalProof4FHE.HasteBoots.HayateSwitch
