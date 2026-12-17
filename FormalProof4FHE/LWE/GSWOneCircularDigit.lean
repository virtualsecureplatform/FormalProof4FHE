import FormalProof4FHE.LWE.GSWOneCircularLayers

/-! # Averaging the hidden-bit prediction game across rows and digits -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open Recycle Restriction

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (h L : ℕ) [NeZero L]

def randomDigit (j : ℕ) : ProbComp Bool := do
  let k ← $ᵗ Fin L
  success a χ K h j k.val

def predict : ProbComp Bool := do
  let j ← $ᵗ Fin (h.choose 2 + 1)
  randomDigit a χ K h L j.val

noncomputable def predictionBias := |(Pr[= true | predict a χ K h L]).toReal - 1/2|

theorem average {m : ℕ} [NeZero m] (G : Fin m → ProbComp Bool) :
    (Pr[= true | ($ᵗ Fin m) >>= G]).toReal - 1/2 =
      (∑ i : Fin m, ((Pr[= true | G i]).toReal - 1/2)) / (m : ℝ) := by
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne m)]

theorem digit_average (hz : (2 : ZMod q)^(a+L) = 0) (j : ℕ) :
    (Pr[= true | randomDigit a χ K h L j]).toReal - 1/2 =
      ((Pr[= true | firstStage a χ K h j]).toReal -
        (Pr[= true | firstStage a χ K h (j+1)]).toReal) / L := by
  unfold randomDigit
  rw [average, ← probOutput_congr rfl (high_law a χ K h j L hz),
    ← probOutput_congr rfl (low_law a χ K h j)]
  simp only [bias]
  change _ = (rate a χ K h j L - rate a χ K h j 0) / _
  rw [← Finset.sum_range_sub (rate a χ K h j) L, Finset.sum_fin_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]

theorem step_eq (hz : (2 : ZMod q)^(a+L) = 0) :
    firstStep a χ K h = L * predictionBias a χ K h L := by
  unfold firstStep adjacent ProbComp.boolDistAdvantage predictionBias predict
  rw [average]
  simp only [digit_average a χ K h L hz, Nat.add_zero]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin, ← sub_div,
    ← Finset.sum_div, ← Finset.sum_sub_distrib, div_right_comm]
  rw [← abs_of_pos (show (0 : ℝ) < L by exact_mod_cast NeZero.pos L),
    ← abs_mul, abs_of_pos (show (0 : ℝ) < L by exact_mod_cast NeZero.pos L),
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne L)]

theorem digit_comparison (hh : h ≤ d) (hz : (2 : ZMod q)^(a+L) = 0) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage
        (($ᵗ BatchTranscript (ZMod q) d (d.choose 2)) >>= K) -
      (((h.choose 2 + 1 : ℕ) * L : ℕ) : ℝ) * predictionBias a χ K h L| ≤
    LearningWithErrors.realAdvantage (binary h (d.choose 2) χ) (suffixTest hh a K (h.choose 2)) := by
  rw [Nat.cast_mul, mul_assoc, ← step_eq a χ K h L hz]
  exact first_comparison hh a χ K

end FormalProof4FHE.LWE.GSWOneCircular.High
