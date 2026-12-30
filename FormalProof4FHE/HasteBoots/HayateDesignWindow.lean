module
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-! Random projected-code checks with the first coefficient fixed to one.
The remaining coordinates are independent even when windows overlap.
See Guruswami and Zheng, proof of Theorem 4.2. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype J]

def symbol (p : V →ₗ[F] F) (L : V →ₗ[F] (J → F)) (a : J → F) : V →ₗ[F] F :=
  p + (dotProductEquiv F J a).comp L

def loss (p : V →ₗ[F] F) (L : V →ₗ[F] (J → F)) (U : Submodule F V) :=
  finrank F (U ⊓ (LinearMap.ker p ⊓ LinearMap.ker L) : Submodule F V)

def valid (p : V →ₗ[F] F) (L : V →ₗ[F] (J → F)) (W : Submodule F V) :=
  univ.filter fun a => W ≤ LinearMap.ker (symbol p L a)

theorem window (p : V →ₗ[F] F) (L : V →ₗ[F] (J → F))
    {W U : Submodule F V} (sub : W ≤ U) :
    (valid p L W).card * Fintype.card F ^ finrank F W ≤
      Fintype.card F ^ (Fintype.card J + loss p L U) := by
  by_cases h : (valid p L W).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨a,ha⟩ := h
  have good := (mem_filter.mp ha).2
  let M := L.domRestrict W
  let D := (LinearMap.range M).dualAnnihilator
  have into (b : ↥(valid p L W)) : dotProductEquiv F J (b.val - a) ∈ D := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨x,rfl⟩
    have hb := LinearMap.mem_ker.mp ((mem_filter.mp b.property).2 x.property)
    have ha := LinearMap.mem_ker.mp (good x.property)
    change p x.val + (dotProductEquiv F J b.val) (M x) = 0 at hb
    change p x.val + (dotProductEquiv F J a) (M x) = 0 at ha
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact add_left_cancel (hb.trans ha.symm)
  let e : ↥(valid p L W) → D := fun b => ⟨_,into b⟩
  have einj : Function.Injective e := by
    intro x y he
    exact Subtype.ext (sub_left_inj.mp ((dotProductEquiv F J).injective
      (congrArg (fun z : D => z.val) he)))
  let T := U ⊓ (LinearMap.ker p ⊓ LinearMap.ker L)
  let B := W.subtype.comp (LinearMap.ker M).subtype
  have inside (x : LinearMap.ker M) : B x ∈ T := by
    have hz : L (B x) = 0 := LinearMap.mem_ker.mp x.property
    have he : p (B x) + (dotProductEquiv F J a) (L (B x)) = 0 :=
      LinearMap.mem_ker.mp (good x.val.property)
    exact ⟨sub x.val.property,by simpa [LinearMap.mem_ker,hz] using he, hz⟩
  have kl : finrank F (LinearMap.ker M) ≤ loss p L U :=
    LinearMap.finrank_le_finrank_of_injective (f := B.codRestrict T inside)
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) he)))
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range M)
  rw [finrank_pi] at dim
  have rk := LinearMap.finrank_range_add_finrank_ker M
  let _ : Fintype D := Fintype.ofInjective (fun x : D => (dotProductEquiv F J).symm x.val)
    (fun _ _ eq => Subtype.ext ((dotProductEquiv F J).symm.injective eq))
  have size := Fintype.card_le_of_injective e einj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := F)] at size
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  change finrank F D + _ ≤ _
  change _ + finrank F D = _ at dim
  omega

variable [Fintype I]

def accepts (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F)) (W : I → Submodule F V) :=
  Fintype.piFinset fun i => valid (p i) (L i) (W i)

omit [FiniteDimensional F V] in
theorem accepts_iff (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))
    (W : I → Submodule F V) (a : I → J → F) :
    a ∈ accepts p L W ↔ ∀ i, W i ≤ LinearMap.ker (symbol (p i) (L i) (a i)) := by
  simp [accepts,valid,Fintype.mem_piFinset]

def totalLoss (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F)) (U : Submodule F V) :=
  ∑ i, loss (p i) (L i) U

theorem independent (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))
    {W : I → Submodule F V} {U : Submodule F V} (sub : ∀ i, W i ≤ U)
    {t : ℕ} (many : finrank F U * t ≤ ∑ i, finrank F (W i)) :
    (accepts p L W).card * Fintype.card F ^ (finrank F U * t) ≤
      Fintype.card (I → J → F) * Fintype.card F ^ totalLoss p L U := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos many)).trans ?_
  rw [accepts,Fintype.card_piFinset,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine (prod_le_prod fun i _ => window (p i) (L i) (sub i)).trans ?_
  rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,smul_eq_mul,card_univ,pow_add,
    Fintype.card_fun,Fintype.card_fun,← pow_mul,Nat.mul_comm (Fintype.card I)]
  exact le_rfl

end
end FormalProof4FHE.HasteBoots.HayateDesign
