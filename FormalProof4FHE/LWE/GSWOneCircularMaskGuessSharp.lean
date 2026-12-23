import FormalProof4FHE.LWE.GSWOneCircularMaskGuessPairFamily
import FormalProof4FHE.LWE.GSWOneCircularCornerComplete

/-! # The sharp energy inequality for responses fixed on the empty set and singletons -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Sharp
open Prediction Interaction Tangent.Clique GSWSampling

variable {d n : ℕ}

noncomputable def spike (T : Groups d) : ℝ :=
  if T ∈ Corner.small d then 1 else 0

theorem spike_empty : spike (∅ : Groups d) = 1 := by simp [spike, Corner.small]

theorem spike_single (i : Fin d) : spike {i} = 1 := by simp [spike, Corner.small_iff]

theorem spike_pair (i j : Fin d) (h : i ≠ j) : spike {i,j} = 0 := by
  simp [spike, Corner.small_iff, h]

theorem spike_energy :
    (𝔼 T : Groups d, (spike T)^2) = ((d:ℝ)+1) / 2^d := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_finset, Fintype.card_fin]
  simp only [spike, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Corner.small_card, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

variable (F : Bits n → Groups d → ℝ)

noncomputable def gap := 𝔼 s, F s ∅
noncomputable def normSq := 𝔼 s, 𝔼 T, (F s T)^2
noncomputable def residual (s : Bits n) (T : Groups d) := F s T - gap F * spike T

def pinned := ∀ s T, T ∈ Corner.small d → F s T = F s ∅

theorem inner (h : pinned F) :
    (𝔼 s, 𝔼 T, F s T * spike T) = gap F * (((d:ℝ)+1) / 2^d) := by
  have he (s : Bits n) (T : Groups d) : F s T * spike T = F s ∅ * (spike T)^2 := by
    by_cases ht : T ∈ Corner.small d
    · simp [spike, ht, h s T ht]
    simp [spike, ht]
  simp only [he, ← Finset.mul_expect, spike_energy, ← Finset.expect_mul, gap]

theorem decomposition (h : pinned F) :
    normSq F = (gap F)^2 * (((d:ℝ)+1) / 2^d) + normSq (residual F) := by
  have he (s : Bits n) (T : Groups d) :
      (residual F s T)^2 = (F s T)^2 - 2 * gap F * (F s T * spike T) +
        (gap F)^2 * (spike T)^2 := by
    unfold residual
    ring
  unfold normSq
  simp only [he, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    spike_energy, inner F h, Finset.expect_const Finset.univ_nonempty]
  ring

theorem optimal (h : pinned F) :
    (gap F)^2 * (((d:ℝ)+1) / 2^d) ≤ normSq F := by
  rw [decomposition F h]
  exact le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)

variable {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
local notation "M" => errorCount g n p
local notation "R" => effect g p χ D e

theorem actual_pinned : pinned R := by
  intro s T h
  rw [Corner.small_iff] at h
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp h) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
  have hz : shifted g p e s ∅ = Direct.signal g p s ∅ := by
    rw [← match_phase]
    have ha (a : Bits d) : guessAt a ∅ = a := by
      funext j
      simp [guessAt, Parity.flipBy, Parity.combine]
    rw [ha, Spectrum.hit]
  rw [effect, effect, hz, Spectrum.singleton]

theorem actual_gap : gap R = Direct.curve g p χ D ∅ := by
  rw [gap, Spectrum.origin g p χ D e]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have ha (a : Bits d) : guessAt a ∅ = a := by
    funext j
    simp [guessAt, Parity.flipBy, Parity.combine]
  rw [effect, ← match_phase, ha, Spectrum.hit, Spectrum.invert]

theorem exact :
    16 * LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) =
      (advantage g n p χ D)^2 * (((d:ℝ)+1) / 2^d) + normSq (residual R) := by
  rw [← energy, ← Direct.origin, sq_abs, ← actual_gap g p χ D e]
  exact decomposition R (actual_pinned g p χ D e)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Sharp
