module
public import FormalProof4FHE.HasteBoots.HayateSwitchSchedules

@[expose] public section
/-! List soundness for arbitrary base oracles and ordinary weighted equality for correctly encoded base oracles. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign Plan Route

variable {E : Type} [Field E] [Fintype E] [Algebra Goldilocks E]
    {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

abbrev BaseTable (i : Fin 6) := Table (Input i) (depth i) Goldilocks
abbrev BaseWord (i : Fin 6) := Table (Col i) (depth i) Goldilocks

def baseCode (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) :
    Col i → (Input i → Goldilocks) →ₗ[Goldilocks] Goldilocks :=
  projected (g i) (a i)

def baseWord (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6)
    (b : BaseTable i) : BaseWord i := fun j => bundle (baseCode g a i) j b


def BaseClaim (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (y : BaseWord i)
    (w : Input i → E) (v : Bits (depth i) → E) :=
  ∃ b ∈ parents (baseCode g a i) (stage i).A y, targets w (embed E b) = v

theorem narrow_base (ok : Good g a) (y : BaseWord i) :
    (parents (baseCode g a i) (stage i).A y).card ≤ (stage i).w := by
  have room : ((stage i).w+1)*((stage i).w+1) ≤ Fintype.card Goldilocks := by
    rw [goldilocks_card,← pow_two]
    exact (all_samples i).2.2.2.1
  have h := rows (J := Bits (depth i)) (baseCode g a i) (ok i).2 room
  let f (u : BaseTable i) := fun r j => u j r
  have inj : Function.Injective f := fun _ _ he =>
    funext fun j => funext fun r => congrFun (congrFun he r) j
  have bound := h y ((parents (baseCode g a i) (stage i).A y).image f) (by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hu).2)
  rwa [card_image_of_injective _ inj] at bound

theorem base_pull (b : Basis (Fin 6) Goldilocks E) (unit : b 0 = 1)
    (order : Fintype.card E = Profile.q) (ok : Good g a)
    {y : BaseWord i} {w : Input i → E} {v : Bits (depth i) → E}
    (h : TrueClaim (p := plan g a i) (embed E y) w v) :
    BaseClaim g a i y w v := by
  obtain ⟨u,hu,eq⟩ := h
  let π : E →ₗ[Goldilocks] Goldilocks := (LinearMap.proj 0).comp b.equivFun.toLinearMap
  have one : π 1 = 1 := by
    change b.equivFun 1 0 = 1
    rw [← unit,b.equivFun_self,ite_eq_left rfl]
  have size : (stage i).w < Fintype.card E := by
    rw [order]
    exact lt_of_le_of_lt (params i).2.2.2.1 (by decide +kernel)
  obtain ⟨u',rfl,near⟩ := descend π one (short g a i b ok (depth i)) size y hu
  exact ⟨u',near,eq⟩

theorem honest_parent (ok : Good g a) (b : BaseTable i) {u : BaseTable i}
    (hu : u ∈ parents (baseCode g a i) (stage i).A (baseWord g a i b)) : u = b := by
  have size : (stage i).w < Fintype.card Goldilocks := by
    rw [goldilocks_card]
    exact lt_of_le_of_lt (params i).2.2.2.1 (by decide +kernel)
  have many := (mem_filter.mp hu).2
  funext j r
  have same := list_distance (C := baseCode g a i) (ok i).2 size
      (v := fun j => u j r) (w := fun j => b j r) _ (subset_univ _) many
      (fun k hk => congrFun ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hk).2 r)
  exact congrFun same j

omit [Fintype E] in
theorem exact_base (ok : Good g a) (b : BaseTable i) {w : Input i → E}
    {v : Bits (depth i) → E} (h : BaseClaim g a i (baseWord g a i b) w v) :
    targets w (embed E b) = v := by
  obtain ⟨u,hu,eq⟩ := h
  rwa [← honest_parent ok b hu]


end
end FormalProof4FHE.HasteBoots.HayateSwitch
