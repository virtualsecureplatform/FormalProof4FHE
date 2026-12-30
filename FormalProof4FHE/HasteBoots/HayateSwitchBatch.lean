module
public import FormalProof4FHE.HasteBoots.HayateSwitchHead

@[expose] public section
/-! Batch independently weighted linear equations after the child oracle and all OOD replies are fixed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E J U : Type} [Field E] [Fintype J] [Fintype U]

structure Eqn (J E : Type) where
  w : J → E
  v : E

def Eqn.holds (c : Eqn J E) (a : J → E) := dot c.w a = c.v

def Eqn.batch (c : U → Eqn J E) (β : U → E) : Eqn J E :=
  ⟨fun j => ∑ u, β u * (c u).w j, ∑ u, β u * (c u).v⟩

theorem Eqn.batch_iff (c : U → Eqn J E) (β : U → E) (a : J → E) :
    (Eqn.batch c β).holds a ↔ ∑ u, β u * (dot (c u).w a - (c u).v) = 0 := by
  simp only [holds,batch,dot,mul_sub,mul_sum,sum_mul,mul_assoc,sum_sub_distrib,sub_eq_zero]
  rw [sum_comm]

theorem Eqn.complete (c : U → Eqn J E) (β : U → E) (a : J → E)
    (h : ∀ u, (c u).holds a) : (Eqn.batch c β).holds a := by
  rw [Eqn.batch_iff]
  apply sum_eq_zero
  intro u _
  rw [show dot (c u).w a = (c u).v from h u,sub_self,mul_zero]

theorem hyperplane [Fintype E] (v : U → E) (k : U) (nz : v k ≠ 0) (S : Finset (U → E))
    (vanish : ∀ β ∈ S, ∑ i, β i * v i = 0) :
    S.card * Fintype.card E ≤ Fintype.card (U → E) := by
  let rest (β : ↥S) : {j // j ≠ k} → E := fun i => β.val i
  have inj : Function.Injective rest := by
    intro β γ eq
    have eq' (i) (ne : i ≠ k) : β.val i = γ.val i := congrFun eq ⟨i,ne⟩
    apply Subtype.ext
    funext i
    by_cases h : i = k
    · subst i
      apply mul_right_cancel₀ nz
      apply sub_eq_zero.mp
      have diff := sub_eq_zero.mpr ((vanish _ β.property).trans (vanish _ γ.property).symm)
      rw [← sum_sub_distrib,sum_eq_single k] at diff
      · exact diff
      · exact fun i _ hi => by rw [eq' i hi,sub_self]
      · simp
    exact eq' i h
  have bound := Fintype.card_le_of_injective rest inj
  rw [Fintype.card_coe] at bound
  rw [Fintype.card_congr (Equiv.piSplitAt k (fun _ => E)),Fintype.card_prod,mul_comm]
  exact Nat.mul_le_mul_left _ bound

theorem batch_error [Fintype E] (c : U → Eqn J E) (a : J → E)
    (wrong : ¬∀ u, (c u).holds a) (S : Finset (U → E))
    (passes : ∀ β ∈ S, (Eqn.batch c β).holds a) :
    S.card * Fintype.card E ≤ Fintype.card (U → E) := by
  obtain ⟨k,bad⟩ := not_forall.mp wrong
  exact hyperplane (fun u => dot (c u).w a - (c u).v) k (sub_ne_zero.mpr bad) S
    fun β hβ => (Eqn.batch_iff c β a).mp (passes β hβ)

def represent (f : (J → E) →ₗ[E] E) : J → E :=
  fun j => f (Pi.single j 1)

theorem represent_eq (f : (J → E) →ₗ[E] E) (a : J → E) :
    dot (represent f) a = f a := by
  have eq : ∑ j, a j • (Pi.single j 1 : J → E) = a := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ j, a j • Pi.single j 1) := by
      simp only [dot,represent,map_sum,map_smul,smul_eq_mul]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := congrArg f eq


end
end FormalProof4FHE.HasteBoots.HayateSwitch
