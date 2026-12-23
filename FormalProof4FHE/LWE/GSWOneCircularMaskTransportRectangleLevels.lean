import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleBand

/-! # A one-dimensional list of signed sums after the LWE bounds -/

open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
open Interaction Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

noncomputable def orders (k : ℕ) :=
  (Finset.Icc (scale k) (half k)).filter fun j ↦
    1 < ((half k:ℝ)+1)^(half k-j) * radius D k

noncomputable def level (k j : ℕ) :=
  ∑ x ∈ Finset.univ.filter (fun x : Bits (half k) ↦ (support x).card = j), contribution D k x

noncomputable def remaining (k : ℕ) := ∑ j ∈ orders D k, level D k j

theorem retained (k : ℕ) (x : Bits (half k)) :
    (support x).card ∈ orders D k ↔ scale k ≤ (support x).card ∧ x ∉ upper D k := by
  have hu : (support x).card ≤ half k := by simpa using Finset.card_le_univ (support x)
  simp [orders,upper,Finset.card_compl,hu]

theorem separate (k : ℕ) :
    (∑ x, contribution D k x) - remaining D k =
      ∑ x ∈ upper D k, contribution D k x := by
  have he : remaining D k =
      ∑ x ∈ Finset.univ.filter (fun x : Bits (half k) ↦ (support x).card ∈ orders D k),
        contribution D k x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ (support x).card)
      (fun _ hw ↦ (Finset.mem_filter.mp hw).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    unfold level
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h ↦ ⟨h.symm ▸ hj,h⟩,And.right⟩
  rw [he,sub_eq_iff_eq_add,← Finset.sum_add_sum_compl (upper D k) (contribution D k)]
  congr 1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    exact Finset.mem_compl.mpr ((retained D k x).mp (Finset.mem_filter.mp hx).2).2
  intro x hx ho
  have hl : (support x).card < scale k := lt_of_not_ge fun h ↦
    ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(retained D k x).mpr
      ⟨h,Finset.mem_compl.mp hx⟩⟩)
  exact below D k x hl

theorem top_decay (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) (j : ℕ → ℕ)
    (c : ℕ) (hj : ∀ᶠ k in Filter.atTop, half k ≤ j k + c) :
    negligible (fun k ↦ ENNReal.ofReal |level D k (j k)|) := by
  refine negligible_of_eventuallyLE ?_ (absolute_decay D hc)
  filter_upwards [hj,growing D hc c] with k hk hg
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _))
  intro x hx
  apply hg x
  rw [Finset.card_compl,Fintype.card_fin,(Finset.mem_filter.mp hx).2]
  omega

theorem circular_iff (hp : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (Paired.trial D) k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D k|) := by
  rw [Paired.circular_iff D hp]
  simp only [total_eq,abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (absolute_decay D hc)
  intro k
  rw [separate]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)

theorem circular_of_levels
    (hp : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (Paired.trial D) k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k)))
    (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (ht : ∀ᶠ k in Filter.atTop, ∀ j ∈ orders D k, |level D k j| ≤ b k)
    (hn : negligible (fun k ↦ ENNReal.ofReal (b k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff D hp hc).mpr
  let P : Polynomial ℕ := (Polynomial.X+1)^3 * (Polynomial.X+1)^2 + 1
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hn P)
  filter_upwards [ht] with k hk
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hb k)
  have he : P.eval k = half k + 1 := by simp [P,half,sourceDimension,scale]
  rw [he,Nat.cast_le]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
