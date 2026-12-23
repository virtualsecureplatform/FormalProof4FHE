import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackParityModel

/-! # Counting true fixed points on the projected affine fiber -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace
open Prediction

variable {n : ℕ}


variable (g : Map n) (D : Finset (Bits n))


noncomputable def total (s : Bits n) :=
  ∑ a ∈ D, Sampler.credit g (solve (model g D a)) s

theorem positive (s : Bits n) : 0 ≤ total g D s :=
  Finset.sum_nonneg fun _ _ ↦ Sampler.positive _ _ _

variable {g D} {P : Map n} (hp : Flat P) (hf : Factors g P) (hh : Hits P D) (hd : Space D)
include hp hf hh hd in
theorem lower (s : Bits n) (hs : g s = s) : 1 ≤ (D.card:ℝ) * total g D s := by
  let M := model g D (tag g D s)
  let R := solve M
  have he (x) (h : tag g D x = tag g D s) : M x = g x := by
    unfold M model
    rw [h,assoc,twice,zero]
  have hm : M s = s := (he s rfl).trans hs
  have ht : Flat M := model_flat hp hf hh _
  let label := fun x ↦ tag g D (R x)
  let score := fun (y : Bits n) (x : Bits n) ↦ if label x = y then (1:ℝ) else 0
  have hb (y : Bits n) : (𝔼 x, score y x) ≤ Sampler.density g R := by
    by_cases hy : ∃ b, label b = y
    · obtain ⟨b,rfl⟩ := hy
      have hz : Sampler.density g R =
          𝔼 x, if g (R (mix x s (R b))) = R (mix x s (R b)) then (1:ℝ) else 0 :=
        (Fintype.expect_equiv (exchange s (R b)) _ _ (fun _ ↦ rfl)).symm
      rw [hz]
      apply Finset.expect_le_expect
      intro x _
      by_cases hx : label x = label b
      · have hu : tag g D (R (mix x s (R b))) = tag g D s := by
          have hst : Stable M R := (invariant ht hm (indices n)).1.stable
          rw [hst s (R b) hm (fixed ht hm b),tag_flat g D _ _ _]
          change tag g D (R x) = tag g D (R b) at hx
          rw [hx]
          funext i
          simp [mix,Bool.xor_left_comm,Bool.xor_comm]
        have hw := (he _ hu).symm.trans (fixed ht hm _)
        simp only [score,hx,ite_true]
        exact le_of_eq (ite_eq_left hw).symm
      simp only [score,ite_eq_right hx]
      split <;> norm_num
    apply Finset.expect_le_expect
    intro x _
    simp only [score,ite_eq_right (show label x ≠ y from fun h ↦ hy ⟨x,h⟩)]
    split <;> norm_num
  have h := Finset.sum_le_sum (s := D) (fun y _ ↦ hb y)
  rw [← Finset.expect_sum_comm] at h
  have hl (x) : label x ∈ D := member hp hf hh hd _
  have hu : Sampler.Balanced R s := fun a ↦ (equal ht hm (fixed ht hm a)).symm
  have hle : Sampler.density g R ≤ total g D s := by
    have hq : Sampler.density g R = Sampler.credit g R s := (ite_eq_left hu).symm
    rw [hq]
    exact Finset.single_le_sum (f := fun a ↦ Sampler.credit g (solve (model g D a)) s)
      (fun _ _ ↦ Sampler.positive _ _ _) (member hp hf hh hd s)
  apply le_trans _ (mul_le_mul_of_nonneg_left hle (by positivity))
  simpa [score,hl] using h

theorem hit_of_progress (P : Map n) (d : ℕ) (hc : (Finset.univ.image P).card ≤ 2^d)
    (D : Finset (Bits n)) (h : 2^d ≤ (D.image P).card) : Hits P D := by
  have he := Finset.eq_of_subset_of_card_le
    (Finset.image_mono (show D ⊆ Finset.univ from Finset.subset_univ _) (f := P)) (hc.trans h)
  intro x
  apply Finset.mem_image.mp
  rw [he]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem expected (g : Map n) (s : Bits n) (hs : g s = s) (d : ℕ)
    (hc : SmallImage g (2^d)) :
    1 ≤ ((2:ℝ)^d * 2^d) * trial d (fun D ↦ total g D s) := by
  obtain ⟨U,hu,hc,hf⟩ := hc
  apply (chance hu d).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← scalar]
  apply mono
  intro D hd hcard
  unfold progress
  split
  next h =>
    have hh := h.elim id (hit_of_progress U d hc D)
    exact (lower hu hf hh hd s hs).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (positive _ _ _))
  exact mul_nonneg (by positivity) (positive _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace
