import FormalProof4FHE.LWE.GSWOneCircularTangentConditional

/-! # Secret-dependent weights on the two-batch experiment -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
open Recycle Restriction Extrapolate Prediction GSWSelfKey

theorem second {α β : Type} [Fintype α] [Fintype β] (f g : α → β → ℝ) :
    (𝔼 i, 𝔼 s, f i s * g i s)^2 ≤ (𝔼 i, 𝔼 s, (f i s)^2) * (𝔼 i, 𝔼 s, (g i s)^2) := by
  have join (h : α → β → ℝ) : (𝔼 i, 𝔼 s, h i s) =
      (∑ p : α × β, h p.1 p.2) / (Fintype.card β * (Fintype.card α : ℝ)) := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, div_eq_mul_inv,
      mul_inv_rev, ← Finset.sum_mul]
    ring
  rw [join (fun i s ↦ f i s * g i s), join (fun i s ↦ (f i s)^2),
    join (fun i s ↦ (g i s)^2), div_pow, ← mul_div_mul_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq _ (Function.uncurry f) (Function.uncurry g)) (by positivity)

variable {q d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
  {β : Type} [Fintype β] [SampleableType β] (G : β → Vec q d) (w : β → Bits d → ℝ)

theorem clean_law :
    evalDist (($ᵗ Bits d) >>= clean χ a) = evalDist (Triangle.source a χ d) := by
  unfold Triangle.source
  refine evalDist_bind_congr' _ fun s ↦ ?_
  simp only [clean, fixed, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
  simp only [encode, batch, add_assoc]

theorem marginal (z : Vec q d) :
    (𝔼 s, bias χ a K s z) = value a χ K z := by
  unfold bias value score
  have he : evalDist (Triangle.source a χ d >>= shift a K z) =
      evalDist ((($ᵗ Bits d) >>= clean χ a) >>= shift a K z) := by
    rw [evalDist_bind, evalDist_bind, clean_law]
  rw [probOutput_congr rfl he, bind_assoc,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, Fintype.expect_eq_sum_div_card]

noncomputable def density := 𝔼 i, 𝔼 s, (w i s)^2

noncomputable def weighted :=
  𝔼 i, 𝔼 s, |w i s * bias χ a K s (G i + binaryEmbed s)|

theorem weighted_sq :
    (weighted χ a K G w)^2 ≤ density w *
      (4 * LearningWithErrors.realAdvantage (binary d (d.choose 2 + d.choose 2) χ)
        (test a K G)) := by
  rw [← exact_energy]
  simpa only [weighted, density, energy, abs_mul, sq_abs] using
    second (fun i s ↦ |w i s|) (fun i s ↦ |bias χ a K s (G i + binaryEmbed s)|)

noncomputable def localEnergy (s : Bits d) :=
  𝔼 i, (bias χ a K s (G i + binaryEmbed s))^2

noncomputable def exceptional (B : ℝ) (s : Bits d) :=
  if B * localEnergy χ a K G s < (bias χ a K s 0)^2 then bias χ a K s 0 else 0

theorem exceptional_sq (B : ℝ) (hb : 0 ≤ B) :
    (value a χ K 0 - 𝔼 s, exceptional χ a K G B s)^2 ≤ B *
      (4 * LearningWithErrors.realAdvantage (binary d (d.choose 2 + d.choose 2) χ)
        (test a K G)) := by
  rw [← marginal, ← Finset.expect_sub_distrib, ← exact_energy, energy,
    Finset.expect_comm (f := fun i s ↦ (bias χ a K s (G i + binaryEmbed s))^2),
    Finset.mul_expect]
  refine (mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  unfold exceptional
  split
  · rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hb (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [sub_zero]
    exact le_of_not_gt (by assumption)

noncomputable def retention (s : Bits d) :=
  𝔼 i, if (bias χ a K s 0)^2 ≤ 4 * (bias χ a K s (G i + binaryEmbed s))^2
    then (1 : ℝ) else 0

omit [SampleableType β] in
theorem retention_bound (s : Bits d) :
    retention χ a K G s * (bias χ a K s 0)^2 ≤ 4 * localEnergy χ a K G s := by
  rw [retention, localEnergy, Finset.expect_mul, Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  split
  · rw [one_mul]
    assumption
  · rw [zero_mul]
    positivity

omit [SampleableType β] in
theorem rare (B : ℝ) (hb : 0 ≤ B) (s : Bits d)
    (he : exceptional χ a K G B s ≠ 0) : B * retention χ a K G s < 4 := by
  unfold exceptional at he
  split at he
  next h =>
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (bias χ a K s 0))
    rw [mul_assoc]
    calc
      _ ≤ B * (4 * localEnergy χ a K G s) :=
        mul_le_mul_of_nonneg_left (retention_bound _ _ _ _ _) hb
      _ = 4 * (B * localEnergy χ a K G s) := by ring
      _ < _ := mul_lt_mul_of_pos_left h (by norm_num)
  next => contradiction

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
