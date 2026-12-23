import FormalProof4FHE.LWE.GSWOneCircularRecycle
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCertificate

/-! # Existence of binary high-digit certificates on public masks -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor
open Recycle Carry Fraction LeftoverHash SeededProductTV

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [SampleableType G]
variable {r : ℕ}

noncomputable def loss (A : Recycle.Table G r) :=
  tvDist (binarySubsetSum A <$> ($ᵗ (Fin r → Bool))) ($ᵗ G)

theorem average_loss (r : ℕ) :
    (∑ A : Recycle.Table G r, Pr[= A | $ᵗ Recycle.Table G r].toReal * loss A) ≤
      Real.sqrt (Fintype.card G / (2:ℝ)^r) / 2 := by
  unfold loss
  rw [← tvDist_joint_eq_average]
  have h := leftover_hash_lemma (binarySubsetSum (D := Fin r) (G := G))
    binarySubsetSum_isTwoUniversal
  have hi := evalDist_ideal_eq_joint (Seed := Recycle.Table G r) (Output := G)
  simpa only [tvDist, hi, hashed, joint, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, Recycle.Table] using h

theorem covers (A : Recycle.Table G r) (h : loss A < (Fintype.card G : ℝ)⁻¹ / 2) :
    Function.Surjective (binarySubsetSum A) := by
  intro y
  by_contra hn
  have he : (Finset.univ.filter fun x ↦ binarySubsetSum A x = y) = ∅ := by
    ext x
    simp [show binarySubsetSum A x ≠ y from fun hx ↦ hn ⟨x,hx⟩]
  apply (not_le.mpr h)
  unfold loss
  rw [tvDist_eq_half_sum_abs, div_eq_inv_mul, one_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (Finset.single_le_sum (f := fun z ↦
    |Pr[= z | binarySubsetSum A <$> ($ᵗ (Fin r → Bool))].toReal -
      Pr[= z | $ᵗ G].toReal|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y))
  rw [probOutput_map_uniform_eq_fiberCard, he, probOutput_uniformSample]
  simp

theorem failure_bound (bad : Recycle.Table G r → Prop) [DecidablePred bad]
    (hb : ∀ A, Function.Surjective (binarySubsetSum A) → ¬ bad A) :
    Pr[bad | $ᵗ Recycle.Table G r].toReal ≤
      Fintype.card G * Real.sqrt (Fintype.card G / (2:ℝ)^r) := by
  have hp : 0 < (Fintype.card G : ℝ) := by positivity
  rw [probEvent_eq_sum_fintype_ite, ENNReal.toReal_sum]
  · refine le_trans (b := 2 * Fintype.card G *
      ∑ A : Recycle.Table G r, Pr[= A | $ᵗ Recycle.Table G r].toReal * loss A) ?_ ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A _
      have hl : 0 ≤ loss A := tvDist_nonneg _ _
      split
      next ha =>
        have h : (Fintype.card G : ℝ)⁻¹ / 2 ≤ loss A :=
          le_of_not_gt fun h ↦ hb A (covers A h) ha
        field_simp at h
        linarith only [mul_le_mul_of_nonneg_right h
          (show 0 ≤ Pr[= A | $ᵗ Recycle.Table G r].toReal from ENNReal.toReal_nonneg)]
      next => simp only [ENNReal.toReal_zero]; positivity
    · have h := mul_le_mul_of_nonneg_left (average_loss (G := G) r)
        (show 0 ≤ 2 * (Fintype.card G : ℝ) by positivity)
      linarith
  · intro x _
    split
    · exact probOutput_ne_top
    · simp

end FormalProof4FHE.LWE.GSWOneCircular.Tensor
