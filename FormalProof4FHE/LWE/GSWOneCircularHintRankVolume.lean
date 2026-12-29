import FormalProof4FHE.LWE.GSWOneCircularHintCyclesSecurity

/-! # A bound on the diagonal from the rank and the absolute column averages -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Module Submodule

/-! ## Selecting a basis of tests with all coordinates of modulus at most one -/

section
variable {α E : Type} [Fintype α] [Nonempty α] [AddCommGroup E] [Module ℝ E]

theorem volume {ι : Type} [Fintype ι] (v : α → E) (e : Basis ι ℝ E)
    (a : ι → α) (ha : v ∘ a = ⇑e) :
    ∃ p : ι → α, ∀ x, ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧
      (∑ i, c i • v (p i)) = v x := by
  obtain ⟨p,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : ι → α ↦ |e.det (v ∘ p)|) Finset.univ_nonempty
  have h1 := hm a (Finset.mem_univ _)
  rw [ha, e.det_self, abs_one] at h1
  have hp : 0 < |e.det (v ∘ p)| := zero_lt_one.trans_le h1
  obtain ⟨hli,hsp⟩ := (e.is_basis_iff_det (v := v ∘ p)).mpr (isUnit_iff_ne_zero.mpr
    (abs_pos.mp hp))
  let B := Basis.mk hli hsp.ge
  refine ⟨p, fun x ↦ ⟨B.repr (v x),fun i ↦ ?_,?_⟩⟩
  · have ht := hm (Function.update p i x) (Finset.mem_univ _)
    rw [Function.comp_update] at ht
    have he := LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) (v x)
    change e.det (v ∘ p) * (B.repr (v x)) i =
      e.det (Function.update (v ∘ p) i (v x)) at he
    rw [← he, abs_mul] at ht
    exact le_of_mul_le_mul_left (ht.trans_eq (mul_one _).symm) hp
  simpa only [B,Basis.coe_mk,Function.comp_apply] using B.sum_repr (v x)

noncomputable def dimensionOf (v : α → E) := finrank ℝ (Submodule.span ℝ (Set.range v))

theorem select (v : α → E) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = dimensionOf v ∧
      ∃ p : ι → α, ∀ x, ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧
        (∑ i, c i • v (p i)) = v x := by
  obtain ⟨ι,a,hi,hs,hl⟩ := exists_linearIndependent' ℝ v
  let := Fintype.ofInjective a hi
  let U := Submodule.span ℝ (Set.range (v ∘ a))
  let u : α → U := fun x ↦ ⟨v x,by
    change v x ∈ Submodule.span ℝ (Set.range (v ∘ a))
    rw [hs]
    exact Submodule.subset_span ⟨x,rfl⟩⟩
  obtain ⟨p,hp⟩ := volume u (Basis.span hl) a (by
    funext i
    rw [Basis.span_apply]
    rfl)
  refine ⟨ι,inferInstance,?_,p,fun x ↦ ?_⟩
  · unfold dimensionOf
    rw [← hs,finrank_eq_card_basis (Basis.span hl)]
  obtain ⟨c,hc,he⟩ := hp x
  refine ⟨c,hc,?_⟩
  simpa only [map_sum,map_smul,Submodule.subtype_apply,u] using congrArg U.subtype he

end

/-! ## A diagonal estimate from uniform control of the columns -/

section
variable {α : Type} [Fintype α] [Nonempty α]

theorem diagonal (v : α → α → ℝ) {δ : ℝ}
    (hv : ∀ x, (𝔼 y, |v x y|) ≤ δ) :
    (𝔼 y, |v y y|) ≤ (dimensionOf v : ℝ) * δ := by
  obtain ⟨ι,_,hr,p,hp⟩ := select v
  have ht (y : α) : |v y y| ≤ ∑ i, |v (p i) y| := by
    obtain ⟨c,hc,he⟩ := hp y
    have hx := congrFun he y
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul] at hx
    rw [← hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc i)
  refine (Finset.expect_le_expect (fun y _ ↦ ht y)).trans ?_
  rw [Finset.expect_sum_comm, ← hr]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv (p i))).trans_eq (by simp)

theorem approximate (u v : α → α → ℝ) {δ ε η : ℝ}
    (hu : ∀ x, (𝔼 y, |u x y|) ≤ δ)
    (he : ∀ x, (𝔼 y, |u x y - v x y|) ≤ ε)
    (hd : (𝔼 y, |u y y - v y y|) ≤ η) :
    (𝔼 y, |u y y|) ≤ η + dimensionOf v * (δ+ε) := by
  have triangle (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  refine (Finset.expect_le_expect (fun y _ ↦ triangle (u y y) (v y y))).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add hd (diagonal v fun x ↦ ?_)
  refine (Finset.expect_le_expect fun y _ ↦ ?_).trans
    ((Finset.expect_add_distrib _ _ _).le.trans (add_le_add (hu x) (he x)))
  rw [add_comm,abs_sub_comm]
  exact triangle _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.HintRank
