import FormalProof4FHE.LWE.GSWOneCircularTensorFamily

/-! # Signed subset sums from overlap with every translate -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Difference
open Recycle LeftoverHash SeededProductTV

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [SampleableType G]
  {r : ℕ}

def coversAll (A : Recycle.Table G r) :=
  ∀ z : G, ∃ x y, binarySubsetSum A x - binarySubsetSum A y = z

theorem overlap (A : Recycle.Table G r) (h : loss A < 1/2) : coversAll A := by
  intro z
  by_contra hn
  let M := binarySubsetSum A <$> ($ᵗ (Fin r → Bool))
  let p := fun x ↦ Pr[= x | M].toReal
  let u := fun x ↦ Pr[= x | $ᵗ G].toReal
  let e := fun x ↦ |p x - u x|
  have zero (x : G) (hx : ¬ ∃ b, binarySubsetSum A b = x) : p x = 0 := by
    have he : (Finset.univ.filter fun b ↦ binarySubsetSum A b = x) = ∅ := by
      ext b
      simp [show binarySubsetSum A b ≠ x from fun hb ↦ hx ⟨b,hb⟩]
    unfold p M
    rw [probOutput_map_uniform_eq_fiberCard,he]
    simp
  have bound (x : G) : p x + p (x+z) ≤ e x + e (x+z) := by
    have hu : u (x+z) = u x := by simp [u,probOutput_uniformSample]
    unfold e
    rw [hu]
    by_cases hx : ∃ b, binarySubsetSum A b = x
    · obtain ⟨b,hb⟩ := hx
      have hz : p (x+z) = 0 := zero _ fun ⟨c,hc⟩ ↦ hn ⟨c,b,by rw [hc,hb]; abel⟩
      rw [hz]
      linarith [le_abs_self (p x - u x), neg_le_abs (0-u x)]
    · rw [zero _ hx]
      linarith [le_abs_self (p (x+z) - u x), neg_le_abs (0-u x)]
  have total : ∑ x, p x = 1 := by
    unfold p
    rw [← ENNReal.toReal_sum (fun _ _ ↦ probOutput_ne_top),
      sum_probOutput_eq_one (by simp), ENNReal.toReal_one]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ bound x
  have shift (g : G → ℝ) : ∑ x, g (x+z) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight z) g
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift p,shift e,total] at hh
  unfold loss at h
  rw [tvDist_eq_half_sum_abs] at h
  change 1/2 * (∑ x, e x) < 1/2 at h
  linarith

theorem failure (bad : Recycle.Table G r → Prop) [DecidablePred bad]
    (hb : ∀ A, coversAll A → ¬ bad A) :
    Pr[bad | $ᵗ Recycle.Table G r].toReal ≤ Real.sqrt (Fintype.card G / (2:ℝ)^r) := by
  rw [probEvent_eq_sum_fintype_ite, ENNReal.toReal_sum]
  · refine le_trans (b := 2 * ∑ A : Recycle.Table G r,
      Pr[= A | $ᵗ Recycle.Table G r].toReal * loss A) ?_ ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A _
      split
      next ha =>
        have h : 1/2 ≤ loss A := le_of_not_gt fun h ↦ hb A (overlap A h) ha
        linarith [mul_le_mul_of_nonneg_left h
          (show 0 ≤ Pr[= A | $ᵗ Recycle.Table G r].toReal from ENNReal.toReal_nonneg)]
      next =>
        have := tvDist_nonneg (binarySubsetSum A <$> ($ᵗ (Fin r → Bool))) ($ᵗ G)
        unfold loss
        rw [ENNReal.toReal_zero]
        positivity
    · linarith [average_loss (G := G) r]
  · intro A _
    split
    · exact probOutput_ne_top
    · simp

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Difference
