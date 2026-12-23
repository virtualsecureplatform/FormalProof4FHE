import FormalProof4FHE.LWE.GSWOneCircularSwitchSlice
import FormalProof4FHE.LWE.GSWOneCircularSearchEnergy

/-! # Reconstructing the genuine score using weighted public cut averages -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice
open Restriction Prediction

variable {n d : ℕ}

noncomputable def coefficient (F : Bits n → ℝ) (z : Bits n) :=
  𝔼 t, (Parity.walsh z t : ℝ) * F t

theorem inversion (F : Bits n → ℝ) (t : Bits n) :
    ∑ z, (Parity.walsh z t : ℝ) * coefficient F z = F t := by
  simp only [coefficient, Finset.mul_expect, ← mul_assoc, ← Finset.expect_sum_comm,
    ← Finset.sum_mul, SearchFiber.orthogonal]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_div_cancel_left₀ _ (by positivity)]

structure Probe (n d : ℕ) where
  layout : Fin d ⊕ Fin (n-d) ≃ Fin n
  fixed : Bits (n-d)
  kernel : Bits d → ℝ
  bounded : ∀ t, |kernel t| ≤ 1

variable (F : Bits n → ℝ) (p : Probe n d)

noncomputable def multiplier (z : Bits n) :=
  let xy := (join p.layout Bool).symm z
  coefficient p.kernel xy.1 * (Parity.walsh xy.2 p.fixed : ℝ)

theorem formula :
    ∑ z, multiplier p z * coefficient F z =
      𝔼 t, p.kernel t * F (join p.layout Bool (t,p.fixed)) := by
  have h (z : Bits n) :
      multiplier p z = 𝔼 t, p.kernel t * (Parity.walsh z (join p.layout Bool (t,p.fixed)) : ℝ) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (join p.layout Bool).surjective z
    simp only [multiplier, Equiv.symm_apply_apply, coefficient, Parity.walsh_join,
      Int.cast_mul, Finset.expect_mul]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    ring
  simp only [h, Finset.expect_mul, ← Finset.expect_sum_comm, mul_assoc, ← Finset.mul_sum,
    inversion]

variable {m : ℕ} (P : Fin m → Probe n d) (sign : Fin m → ℝ)

noncomputable def missing (z : Bits n) := 1 - ∑ i, sign i * multiplier (P i) z

noncomputable def tail := ∑ z, missing P sign z * coefficient F z

theorem residual :
    F Parity.emptyBits - tail F P sign =
      ∑ i, sign i * (𝔼 t, (P i).kernel t * F (join (P i).layout Bool (t,(P i).fixed))) := by
  have h := inversion F Parity.emptyBits
  have hz (z : Bits n) : Parity.walsh z Parity.emptyBits = 1 := by
    simp [Parity.walsh,Parity.bitSign,Parity.emptyBits]
  simp only [hz,Int.cast_one,one_mul] at h
  rw [← h,tail]
  simp only [missing, sub_mul, one_mul, Finset.sum_sub_distrib, sub_sub_cancel,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, formula]

theorem bound (ε : ℝ)
    (h : ∀ i, (𝔼 t, |F (join (P i).layout Bool (t,(P i).fixed))|) ≤ ε) :
    |F Parity.emptyBits - tail F P sign| ≤ (∑ i, |sign i|) * ε := by
  rw [residual, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_expect_le _ _).trans ?_) (abs_nonneg _)
  refine le_trans (Finset.expect_le_expect fun t _ ↦ ?_) (h i)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((P i).bounded t)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r m' : ℕ → ℕ} {B : Polynomial ℕ}
  (L : ∀ k, ViewObserver k)
  (plans : ∀ k, Fin (m' k) → Probe (dimension k) (r k))
  (weights : ∀ k, Fin (m' k) → ℝ)

noncomputable def profile (k : ℕ) :=
  gap (native k) (publicSamples k) (fresh k) (L k) (fun _ ↦ false)

/-- The number of probes is unrestricted. Only their total absolute
weight enters the reduction. -/
theorem approximation (N : Polynomial ℕ) (hl : Hard r) (hd : Small L B)
    (hw : ∀ k, (∑ i, |weights k i|) ≤ ((N.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k) -
        (|tail (profile L k) (plans k) (weights k)|)|) := by
  obtain ⟨ε,hε,h⟩ := uniform B hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hε N)
  intro k
  rw [← origin, ← ENNReal.ofReal_natCast]
  have he := bound (profile L k) (plans k) (weights k) (ε k) fun i ↦
    h k _ (hd k) (plans k i).layout (fun _ ↦ false) (plans k i).fixed
  refine (ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le _ _).trans he)).trans ?_
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw k)) _

theorem secure_of_reconstruction (N : Polynomial ℕ) (hl : Hard r) (hd : Small L B)
    (hw : ∀ k, (∑ i, |weights k i|) ≤ ((N.eval k : ℕ) : ℝ))
    (hc : ∀ k z, coefficient (profile L k) z ≠ 0 →
      ∑ i, weights k i * multiplier (plans k i) z = 1) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  refine negligible_of_le ?_ (approximation L plans weights N hl hd hw)
  intro k
  have hz : tail (profile L k) (plans k) (weights k) = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h : coefficient (profile L k) z = 0
    · rw [h,mul_zero]
    · rw [missing,hc k z h,sub_self,zero_mul]
  rw [hz,abs_zero,sub_zero]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

def character (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (x : Bits d) : Probe n d where
  layout := e
  fixed := Parity.emptyBits
  kernel t := Parity.walsh x t
  bounded t := by
    rcases Parity.unit x t with h|h <;> norm_num [h]

theorem selects (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (x : Bits d) (z : Bits n) :
    multiplier (character e x) z =
      if ((join e Bool).symm z).1 = x then 1 else 0 := by
  have hz (w : Bits (n-d)) : Parity.walsh w Parity.emptyBits = 1 := by
    simp [Parity.walsh,Parity.bitSign,Parity.emptyBits]
  have comm (a b : Bits d) : Parity.walsh a b = Parity.walsh b a := by
    simp [Parity.walsh, Bool.and_comm]
  simp only [multiplier, character, hz, Int.cast_one, mul_one, coefficient,
    Fintype.expect_eq_sum_div_card]
  let w := ((join e Bool).symm z).1
  have he (t : Bits d) : (Parity.walsh w t : ℝ) * Parity.walsh x t =
      (Parity.walsh t w : ℝ) * Parity.walsh t x := by rw [comm w t,comm x t]
  change (∑ t, (Parity.walsh w t : ℝ) * Parity.walsh x t) / (Fintype.card (Bits d) : ℝ) =
    if w = x then 1 else 0
  simp only [he, SearchFiber.orthogonal]
  split <;> simp

theorem secure_of_projection (N : Polynomial ℕ) (hl : Hard r) (hd : Small L B)
    (u : ∀ k, LayoutAt r k) (x : ∀ k, Fin (m' k) → Bits (r k))
    (hs : ∀ k, m' k ≤ N.eval k) (hi : ∀ k, Function.Injective (x k))
    (hc : ∀ k z, coefficient (profile L k) z ≠ 0 →
      ((join (u k) Bool).symm z).1 ∈ Set.range (x k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  refine secure_of_reconstruction L (fun k i ↦ character (u k) (x k i))
    (fun _ _ ↦ 1) N hl hd ?_ ?_
  · intro k
    simpa using (show ((m' k : ℕ) : ℝ) ≤ ((N.eval k : ℕ) : ℝ) from Nat.cast_le.mpr (hs k))
  · intro k z hz
    obtain ⟨j,hj⟩ := hc k z hz
    simp only [selects, one_mul, ← hj, (hi k).eq_iff]
    simp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice
