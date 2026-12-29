import FormalProof4FHE.LWE.GSWOneCircularGroupGraphUniform

/-! # Alternating sums over unions of overlapping sets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupUnion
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
open FreeSet (index)

/-! ## Inclusion and exclusion over possibly overlapping sets -/

section
variable {E : Type} [DecidableEq E]
local notation "Family" => Finset (Finset E)

def join (S : Family) := S.biUnion id

noncomputable def alternating (S : Family) (f : Finset E → ℝ) :=
  ∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (join T)

theorem start (f : Finset E → ℝ) : alternating ∅ f = f ∅ := by
  simp [alternating,join]

theorem more (U : Finset E) (S : Family) : join (insert U S) = join S ∪ U := by
  rw [join,Finset.biUnion_insert,id,Finset.union_comm,join]

theorem inside (S : Family) {U : Finset E} (h : U ∈ S) : U ⊆ join S :=
  fun _ hi ↦ Finset.mem_biUnion.mpr ⟨U,h,hi⟩

theorem step {U : Finset E} {S : Family} (h : U ∉ S) (f : Finset E → ℝ) :
    alternating (insert U S) f = alternating S f - alternating S (fun G ↦ f (G ∪ U)) := by
  unfold alternating
  rw [Finset.sum_powerset_insert h,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T ht ↦ ?_
  have hn : U ∉ T := fun hx ↦ h ((Finset.mem_powerset.mp ht) hx)
  rw [Finset.card_insert_of_notMem hn,pow_succ,more]
  ring

theorem cancel {U : Finset E} {S : Family} (h : U ∈ S) {f : Finset E → ℝ}
    (hf : ∀ G, f (G ∪ U) = f G) : alternating S f = 0 := by
  have hx : (fun G ↦ f (G ∪ U)) = f := funext hf
  have he := step (Finset.notMem_erase U S) f
  rw [Finset.insert_erase h,hx,sub_self] at he
  exact he

/-- Each term has its own set in S which can be added without changing the term.
The index type and the terms are unrestricted. -/
def Local (S : Family) (f : Finset E → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (g : I → Finset E → ℝ),
    (∀ G, f G = ∑ i, g i G) ∧ ∀ i, ∃ U ∈ S, ∀ G, g i (G ∪ U) = g i G

theorem vanishes (S : Family) {f : Finset E → ℝ} (hf : Local S f) : alternating S f = 0 := by
  obtain ⟨I,_,g,hg,hu⟩ := hf
  have he (i : I) : alternating S (g i) = 0 := by
    obtain ⟨U,hi,h⟩ := hu i
    exact cancel hi h
  have hr : alternating S f = ∑ i, alternating S (g i) := by
    unfold alternating
    simp_rw [hg,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp [hr,he]

theorem error (S : Family) (f : Finset E → ℝ) :
    |f ∅ - alternating S f| ≤ ∑ T ∈ S.powerset.erase ∅, |f (join T)| := by
  have he : (∅ : Family) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  unfold alternating
  rw [← Finset.add_sum_erase _ _ he]
  simp only [Finset.card_empty,pow_zero,one_mul,show join (∅ : Family) = ∅ by simp [join],
    sub_add_cancel_left,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

end

/-! ## Bounding the coefficient of a particular union -/

section
variable {E : Type} [DecidableEq E]
local notation "Family" => Finset (Finset E)

noncomputable def lower (G H : Finset E) : ℝ := if H ⊆ G then 1 else 0

theorem empty_lower (S : Family) (G : Finset E) (hn : ∀ V ∈ S, ¬ V ⊆ G) :
    alternating S (lower G) = 1 := by
  unfold alternating
  rw [Finset.sum_eq_single ∅]
  · simp [lower,join]
  · intro T ht he
    obtain ⟨V,hv⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hm := hn V (Finset.mem_powerset.mp ht hv)
    have h : ¬join T ⊆ G := fun hj ↦ hm ((inside T hv).trans hj)
    rw [lower,ite_eq_right h,mul_zero]
  simp

theorem small (S : Family) (G : Finset E) : |alternating S (lower G)| ≤ 1 := by
  by_cases h : ∃ V ∈ S, V ⊆ G
  · obtain ⟨V,hv,hu⟩ := h
    have he (H : Finset E) : lower G (H ∪ V) = lower G H := by
      simp [lower,Finset.union_subset_iff,hu]
    rw [cancel hv he,abs_zero]
    exact zero_le_one
  push Not at h
  rw [empty_lower S G h,abs_one]

theorem signs (G : Finset E) :
    (∑ V ∈ G.powerset, (-1:ℝ)^V.card) = if G = ∅ then 1 else 0 := by
  by_cases h : G = ∅
  · simp [h]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
  rw [ite_eq_right h,← Finset.insert_erase hi,Finset.sum_powerset_insert (Finset.notMem_erase _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun V hv ↦ ?_
  have hn : i ∉ V := fun hx ↦ Finset.notMem_erase i G ((Finset.mem_powerset.mp hv) hx)
  rw [Finset.card_insert_of_notMem hn,pow_succ]
  ring

theorem exact_union (G H : Finset E) :
    (if H = G then (1:ℝ) else 0) = ∑ V ∈ G.powerset, (-1:ℝ)^V.card * lower (G \ V) H := by
  by_cases h : H ⊆ G
  · have he : G.powerset.filter (fun V ↦ H ⊆ G \ V) = (G \ H).powerset := by
      ext V
      simp [Finset.subset_sdiff,h,disjoint_comm]
    simp only [lower,mul_ite,mul_one,mul_zero,← Finset.sum_filter,he,signs]
    have hh : G \ H = ∅ ↔ H = G :=
      Finset.sdiff_eq_empty_iff_subset.trans ⟨fun ht ↦ h.antisymm ht,fun ht ↦ ht ▸ le_rfl⟩
    simp only [hh]
  have hh : H ≠ G := fun he ↦ h (he ▸ Finset.Subset.refl _)
  rw [ite_eq_right hh]
  symm
  refine Finset.sum_eq_zero fun V _ ↦ ?_
  have hn : ¬H ⊆ G \ V := fun hu ↦ h (hu.trans Finset.sdiff_subset)
  rw [lower,ite_eq_right hn,mul_zero]

noncomputable def coeff (S : Family) (G : Finset E) :=
  alternating S (fun H ↦ if H = G then (1:ℝ) else 0)

theorem bound (S : Family) (G : Finset E) : |coeff S G| ≤ (2:ℝ)^G.card := by
  have he : coeff S G = ∑ V ∈ G.powerset, (-1:ℝ)^V.card * alternating S (lower (G \ V)) := by
    unfold coeff alternating
    simp_rw [exact_union,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun V _ ↦ Finset.sum_congr rfl fun T _ ↦ mul_left_comm _ _ _)
  rw [he]
  have hh : (2:ℝ)^G.card = ∑ _ ∈ G.powerset, (1:ℝ) := by simp
  rw [hh]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun V _ ↦ ?_)
  simpa [abs_mul] using small S (G \ V)

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupUnion
