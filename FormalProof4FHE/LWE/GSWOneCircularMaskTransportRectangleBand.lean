import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleEnergyFamily
import FormalProof4FHE.LWE.GSWOneCircularShuffleSize

/-! # Removing a growing band of nearly full split sets -/

open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
open Interaction Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

noncomputable def radius (k : ℕ) := Real.sqrt (second D k)

theorem radius_sq (k : ℕ) : (radius D k)^2 = second D k :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem small_radius (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (radius D k)) := by
  apply Tangent.Joint.decay
  simp_rw [radius_sq]
  exact decay D hc

theorem sum_sq (k : ℕ) (A : Finset (Bits (half k))) :
    (∑ x ∈ A, |contribution D k x|)^2 ≤ (A.card : ℝ) * (radius D k)^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1:ℝ)) (fun x ↦ |contribution D k x|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs] at hh
  rw [radius_sq]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
    (by positivity))

noncomputable def upper (k : ℕ) :=
  Finset.univ.filter fun x : Bits (half k) ↦
    ((half k:ℝ)+1)^((support x)ᶜ.card) * radius D k ≤ 1

theorem size (k : ℕ) : ((upper D k).card : ℝ) * radius D k ≤ 1 := by
  by_cases h : (upper D k).Nonempty
  · obtain ⟨w,hw,hm⟩ := Finset.exists_max_image (upper D k)
      (fun v ↦ (support v)ᶜ.card) h
    have hs : (upper D k).card ≤ (Internal.Shuffle.small (half k) (support w)ᶜ.card).card := by
      apply Finset.card_le_card_of_injOn (fun x ↦ (support x)ᶜ)
      · exact fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm v hv⟩
      intro x _ y _ he
      have hx : support x = support y := compl_injective he
      funext i
      have ht : i ∈ support x ↔ i ∈ support y := by rw [hx]
      simpa [support] using ht
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (Finset.mem_filter.mp hw).2
    exact_mod_cast hs.trans (Internal.Shuffle.small_card _ _)
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem absolute_decay (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (∑ x ∈ upper D k, |contribution D k x|)) := by
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (small_radius D hc)
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine (sum_sq D k _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (size D k)

theorem growing (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) (j : ℕ) :
    ∀ᶠ k in Filter.atTop, ∀ x : Bits (half k), (support x)ᶜ.card ≤ j → x ∈ upper D k := by
  let P : Polynomial ℕ := ((Polynomial.X+1)^3 * (Polynomial.X+1)^2 + 1)^j
  have hz := negligible_polynomial_mul (small_radius D hc) P 0
  simp only [pow_zero,one_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with k hk
  have he : P.eval k = (half k + 1)^j := by simp [P,half,sourceDimension,scale]
  change ((P.eval k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (radius D k) < 1 at hk
  rw [he,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hk
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hx) (Real.sqrt_nonneg _)) hk.le⟩

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
