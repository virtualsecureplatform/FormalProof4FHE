import FormalProof4FHE.LWE.GSWOneCircularGroupUnionWeights

/-! # Two bounds on the total cost of inclusion and exclusion -/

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
open Tangent.Clique.Direct.Flip.Original (size)

/-! ## The total charge by set count and by union size -/

section
variable {E : Type} [DecidableEq E]
local notation "Family" => Finset (Finset E)

theorem mono {S T : Family} (h : T ⊆ S) : join T ⊆ join S := by
  intro e he
  obtain ⟨V,hv,hx⟩ := Finset.mem_biUnion.mp he
  exact inside S (h hv) hx

theorem support (S : Family) {G : Finset E} (hg : G ≠ ∅) (h : coeff S G ≠ 0) :
    ∃ V ∈ S, V ⊆ G := by
  by_contra hn
  apply h
  refine Finset.sum_eq_zero ?_
  intro T ht
  have hne : join T ≠ G := by
    rintro rfl
    have hx : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun he ↦ hg (by rw [he]; simp [join]))
    obtain ⟨V,hv⟩ := hx
    exact hn ⟨V,Finset.mem_powerset.mp ht hv,inside T hv⟩
  dsimp only
  rw [ite_eq_right hne,mul_zero]

theorem zero (S : Family) (hs : ∅ ∉ S) : coeff S ∅ = 1 := by
  have he : coeff S ∅ = alternating S (lower ∅) := by simp [coeff,alternating,lower]
  rw [he]
  exact empty_lower S _ (fun V hv h ↦ hs ((Finset.subset_empty.mp h) ▸ hv))

theorem expand (S : Family) (f : Finset E → ℝ) :
    alternating S f = ∑ G ∈ (join S).powerset, coeff S G * f G := by
  unfold coeff alternating
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (join S).powerset)]
  apply Finset.sum_congr rfl
  intro T ht
  have hj : join T ∈ (join S).powerset := Finset.mem_powerset.mpr
    (mono (Finset.mem_powerset.mp ht))
  simp [mul_ite,ite_mul,Finset.sum_ite_eq,hj]

noncomputable def mass (S : Family) := ∑ G ∈ (join S).powerset, |coeff S G|

theorem by_sets (S : Family) : mass S ≤ (2:ℝ)^S.card := by
  calc
    _ ≤ ∑ G ∈ (join S).powerset, ∑ T ∈ S.powerset, if join T = G then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun G _ ↦ ?_
      unfold coeff alternating
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
      by_cases ht : join T = G <;> simp [ht]
    _ = ∑ _ ∈ S.powerset, (1:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T ht ↦ ?_
      have hj : join T ∈ (join S).powerset := Finset.mem_powerset.mpr
        (mono (Finset.mem_powerset.mp ht))
      simp [Finset.sum_ite_eq,hj]
    _ = _ := by simp

theorem triple (G : Finset E) : (∑ T ∈ G.powerset, (2:ℝ)^T.card) = 3^G.card := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert i G hi ih =>
    rw [Finset.sum_powerset_insert hi,ih,Finset.card_insert_of_notMem hi,pow_succ]
    have he : (∑ T ∈ G.powerset, (2:ℝ)^(insert i T).card) = 3^G.card * 2 := by
      rw [← ih,Finset.sum_mul]
      refine Finset.sum_congr rfl fun T ht ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ hi (Finset.mem_powerset.mp ht h)),pow_succ]
    rw [he]
    ring

theorem by_union (S : Family) : mass S ≤ (3:ℝ)^(join S).card := by
  rw [← triple]
  exact Finset.sum_le_sum fun G _ ↦ bound S G

end

/-! ## Comparing the empty graph with its remaining interaction -/

section
variable {E : Type} [DecidableEq E]
local notation "Family" => Finset (Finset E)

theorem closed (S : Family) (hs : ∅ ∉ S) (f : Finset E → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : ∀ G, (∃ V ∈ S, V ⊆ G) → |f G| ≤ δ) :
    |f ∅ - alternating S f| ≤ mass S * δ := by
  have he : (∅ : Finset E) ∈ (join S).powerset := by simp
  rw [expand,← Finset.add_sum_erase _ _ he,zero S hs,one_mul,sub_add_cancel_left,abs_neg,
    mass,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ∅ _)
      (fun _ _ _ ↦ mul_nonneg (abs_nonneg _) hd)))
  refine Finset.sum_le_sum fun G hg ↦ ?_
  by_cases h : coeff S G = 0
  · simp [h]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb G (support S (Finset.mem_erase.mp hg).1 h))
    (abs_nonneg _)

theorem finite (S : Family) (hs : ∅ ∉ S) {f : Finset E → ℝ} (hl : Local S f) {δ : ℝ}
    (hd : 0 ≤ δ) (hb : ∀ G, (∃ V ∈ S, V ⊆ G) → |f G| ≤ δ) :
    |f ∅| ≤ mass S * δ := by
  simpa only [vanishes S hl,sub_zero] using closed S hs f hd hb

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupUnion
