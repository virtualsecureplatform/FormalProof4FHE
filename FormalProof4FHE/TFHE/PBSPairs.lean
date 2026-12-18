module

public import FormalProof4FHE.TFHE.PBSStock

@[expose] public section

/-! Stock gadget rounding. The body is charged deterministically, and each
mask contributes its full squared range. Only distinct mask pairs require
a statistical hypothesis. -/

open MeasureTheory ProbabilityTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Projected

open Words Words.Fourier.Stockham

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Step := Fin stock.n
abbrev Rotation := RotationData stock 49200

def field (r : Ω → Rotation) (i : Step) (j : Fin 1025) (ω : Ω) : ℝ :=
  (r ω).term (i,j)

variable {r : Ω → Rotation}

omit [MeasurableSpace Ω] in
theorem field_bound (r : Ω → Rotation) (i : Step) (j : Fin 1025) (ω : Ω) :
    |field r i j ω| ≤ 1/524288 := by
  refine ((r ω).term_le (i,j)).trans ?_
  norm_num [stock, tfhepp, halfStep]

theorem measurable_projection (hm : ∀ i j, Measurable (field r i j)) (i : Step) :
    Measurable (projection r i) :=
  Finset.measurable_fun_sum _ (fun j _ => hm i j)

def cross (r : Ω → Rotation) (i : Step) (j k : Fin 1024) (ω : Ω) :=
  weight (projection r) i.val ω * (field r i j.succ ω * field r i k.succ ω)

/-- An ordered cross product can consume 1/16384 of one squared radius.
There is no constraint on negative cross products. -/
structure PairLaw (μ : Measure Ω) (r : Ω → Rotation) : Prop where
  measurable : ∀ i j, Measurable (field r i j)
  mixed : ∀ i (j k : Fin 1024), j ≠ k →
    (∫ ω, cross r i j k ω ∂μ) ≤ (1/2^52) * ∫ ω, weight (projection r) i.val ω ∂μ

omit [MeasurableSpace Ω] in
private theorem cross_bound (r : Ω → Rotation) (i : Step) (j k : Fin 1024) (ω : Ω) :
    |cross r i j k ω| ≤ (1/2^38) * weight (projection r) i.val ω := by
  have hw : 0 ≤ weight (projection r) i.val ω := (Real.exp_pos _).le
  rw [cross, abs_mul, abs_of_nonneg hw, abs_mul, mul_comm (1/2^38 : ℝ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (field_bound _ _ _ _)
    (field_bound _ _ _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)) hw

private theorem cross_integrable (hm : ∀ i j, Measurable (field r i j))
    (i : Step) (j k : Fin 1024) : Integrable (cross r i j k) μ := by
  have hw := integrable_weight (μ := μ) (measurable_projection hm) (small accepted r) i.val
  refine (hw.const_mul (1/2^38 : ℝ)).mono'
    (hw.aestronglyMeasurable.mul ((hm i j.succ).mul (hm i k.succ)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact cross_bound r i j k ω

private theorem mask_square (h : PairLaw μ r) (i : Step) :
    (∫ ω, ∑ j : Fin 1024, ∑ k : Fin 1024, cross r i j k ω ∂μ) ≤
      (1088/2^38) * ∫ ω, weight (projection r) i.val ω ∂μ := by
  let w := weight (projection r) i.val
  have hw := integrable_weight (μ := μ) (measurable_projection h.measurable) (small accepted r) i.val
  have hw0 : 0 ≤ ∫ ω, w ω ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hi (j k : Fin 1024) := cross_integrable (μ := μ) h.measurable i j k
  have hj (j : Fin 1024) :
      (∫ ω, ∑ k : Fin 1024, cross r i j k ω ∂μ) ≤
        (1/2^38 + 1024/2^52) * ∫ ω, w ω ∂μ := by
    rw [integral_finsetSum _ (fun k _ => hi j k)]
    refine le_trans (b := ∑ k : Fin 1024, ((if k = j then (1/2^38) * (∫ ω, w ω ∂μ) else 0) +
      (1/2^52) * ∫ ω, w ω ∂μ)) (Finset.sum_le_sum ?_) ?_
    · intro k _
      split
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [← integral_const_mul]
        exact integral_mono (hi j k) (hw.const_mul _) fun ω =>
          (le_abs_self _).trans (cross_bound r i j k ω)
      · rw [zero_add]
        exact h.mixed i j k (Ne.symm ‹k ≠ j›)
    · simp [Finset.sum_add_distrib]
      linarith
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  refine (Finset.sum_le_sum (fun j _ => hj j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold w
  exact le_of_eq (by push_cast; ring)


omit [MeasurableSpace Ω] in
private theorem whole_square (r : Ω → Rotation) (i : Step) (ω : Ω) :
    weight (projection r) i.val ω * (projection r i ω)^2 ≤
      33 * (1/2^38) * weight (projection r) i.val ω +
      (33/32) * ∑ j : Fin 1024, ∑ k : Fin 1024, cross r i j k ω := by
  let a := field r i 0 ω
  let b := ∑ j : Fin 1024, field r i j.succ ω
  have h : projection r i ω = a + b := Fin.sum_univ_succ (fun j => field r i j ω)
  have ha : a^2 ≤ 1/2^38 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (field_bound r i 0 ω) 2).trans (by norm_num)
  have he : (∑ j : Fin 1024, ∑ k : Fin 1024, cross r i j k ω) =
      weight (projection r) i.val ω * b^2 := by
    simp only [cross, b, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h, he]
  have hq : (a + b)^2 ≤ 33 * (1/2^38) + 33/32 * b^2 := by
    nlinarith [sq_nonneg (32*a-b)]
  exact (mul_le_mul_of_nonneg_left hq (show 0 ≤ weight (projection r) i.val ω from
    (Real.exp_pos _).le)).trans_eq (by ring)

/-- Worst-case body and diagonal contributions, even for correlated
selectors and secret coefficients. -/
def PairLaw.moments (h : PairLaw μ r) : Moments μ (projection r) where
  measurable := measurable_projection h.measurable
  q _ := 1155/2^38
  nonneg _ := by norm_num
  budget := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [stock, tfhepp]
  step i := by
    have hw := integrable_weight (μ := μ) (measurable_projection h.measurable) (small accepted r) i.val
    have hi := integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ
      fun k _ => cross_integrable (μ := μ) h.measurable i j k
    refine (integral_mono (weighted_integrable (measurable_projection h.measurable) (small accepted r) i)
      ((hw.const_mul _).add (hi.const_mul _)) (whole_square r i)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hw.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
    linarith only [mask_square h i]

/-- Reflection about the half-unit tie of the discarded 14-bit field. -/
theorem reflect_rounding (x y : ℤ) (h : (x+y+1) % 16384 = 0) :
    roundingError x 14 + roundingError y 14 = -1 := by
  norm_num [roundingError, halfStep]
  omega


/-- A witness can permute draws separately for each pair and step.
Inactive terms can stay fixed. The statistic of earlier steps must be
preserved, since a symmetry of marginal low bits alone is insufficient. -/
def Reflected (r : Ω → Rotation) (i : Step) (j k : Fin 1024) (ω ω' : Ω) : Prop :=
  total (projection r) i.val ω' = total (projection r) i.val ω ∧
  field r i k.succ ω' = field r i k.succ ω ∧
  (field r i j.succ ω' = -field r i j.succ ω ∨
    ((r ω').weight i j.succ = (r ω).weight i j.succ ∧
      ((r ω').coeff i j.succ + (r ω).coeff i j.succ + 1) % 16384 = 0))

omit [MeasurableSpace Ω] in
theorem reflected_sum {i : Step} {j k : Fin 1024} {ω ω' : Ω}
    (h : Reflected r i j k ω ω') :
    cross r i j k ω' + cross r i j k ω ≤
      2 * (1/2^52) * weight (projection r) i.val ω := by
  obtain ⟨ht,hk,hj⟩ := h
  have he : |field r i j.succ ω' + field r i j.succ ω| ≤ 1/2^32 := by
    rcases hj with hneg | ⟨hw,hc⟩
    · rw [hneg, neg_add_cancel, abs_zero]; norm_num
    change |((r ω').weight i j.succ : ℝ) * roundingError ((r ω').coeff i j.succ) 14 / 2^32 +
      ((r ω).weight i j.succ : ℝ) * roundingError ((r ω).coeff i j.succ) 14 / 2^32| ≤ _
    rw [hw, ← add_div, ← mul_add, ← Int.cast_add, reflect_rounding _ _ hc]
    have hb : |((r ω).weight i j.succ : ℝ)| ≤ 1 := by exact_mod_cast (r ω).small i j.succ
    simpa [abs_div, abs_mul] using div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2^32)
  have hw : weight (projection r) i.val ω' = weight (projection r) i.val ω := by
    rw [weight, weight, ht]
  rw [cross, cross, hw, hk, ← mul_add, ← add_mul, mul_comm (2 * (1/2^52) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul he (field_bound r i k.succ ω) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem PairLaw.ofReflection (hm : ∀ i j, Measurable (field r i j))
    (h : ∀ i j k, j ≠ k → ∃ e : Ω ≃ᵐ Ω, MeasurePreserving e μ μ ∧
      ∀ᵐ ω ∂μ, Reflected r i j k ω (e ω)) : PairLaw μ r where
  measurable := hm
  mixed i j k hjk := by
    obtain ⟨e,he,hpair⟩ := h i j k hjk
    have hi := cross_integrable (μ := μ) hm i j k
    have hw := integrable_weight (μ := μ) (measurable_projection hm) (small accepted r) i.val
    have hle := integral_mono_ae ((he.integrable_comp_of_integrable hi).add hi)
      (hw.const_mul (2 * (1/2^52 : ℝ))) (hpair.mono (fun _ hω => reflected_sum hω))
    rw [integral_add' (he.integrable_comp_of_integrable hi) hi, integral_const_mul] at hle
    simp only [Function.comp_apply] at hle
    rw [he.integral_comp'] at hle
    linarith


/-- The initial accumulator is a rotation of a trivial encryption. Its
mask, and hence every mask difference in the first step, is zero. -/
theorem first_mask (t : Twiddles) (center : ℤ) (lut : LUT)
    (s : Setup stock) (x : Errors stock) (i : Step) (hi : i.val = 0) (j : Fin 1024) :
    (path (backend t) (bounded t) center lut s x).term (i,j.succ) = 0 := by
  have h : s.diff (backend t s) center x lut i false = fun _ => 0 := by
    funext b
    simp only [Setup.diff, Setup.acc, hi, states, difference, firstAcc, store, shift,
      Words.extend, table, Pi.sub_apply, Bool.false_eq_true, ↓reduceIte, mul_zero,
      Int.zero_emod, sub_zero]
  change ((signs s.highKey (s.address center x |>.key i)
    ((s.address center x).target (i.val+1)) j.succ : ℤ) : ℝ) *
    roundingError (gathered (s.diff (backend t s) center x lut i)
      ((s.address center x).target (i.val+1)) j.succ) 14 / 2^32 = 0
  norm_num [gathered, h, roundingError, halfStep]

variable {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {lut : LUT} {center : ℤ} {bit : Bool}

def runData (t : Twiddles) (center : ℤ) (lut : LUT) (setup : A → Setup stock)
    (seed : Ω → A) (draw : Ω → WordTape stock) (ω : Ω) : Rotation :=
  path (backend t) (bounded t) center lut (setup (seed ω)) (values (draw ω))

private theorem seed_word_measurable {p : Params} (f : A × WordTape p → ℝ)
    {seed : Ω → A} {draw : Ω → WordTape p} (hs : Measurable seed) (hd : Measurable draw) :
    Measurable (fun ω => f (seed ω, draw ω)) :=
  (measurable_of_countable f).comp (hs.prodMk hd)

/-- A sufficient symmetry on the original joint experiment after the
first step. No pairing of the body or distribution of FFT errors is used. -/
theorem paired40 (t : Twiddles) (rows : RowLaws stock)
    (src : WordSource μ rows.br.measure rows) (seed : Ω → A)
    (hs : Measurable seed) (hd : Measurable src.draw) (hi : IndepFun seed src.draw μ)
    (setup : A → Setup stock) (hw : checkWindow lut center bit = true)
    (hm : MaskLaw μ (setup ∘ seed))
    (hp : ∀ (i : Step) (j k : Fin 1024), i.val ≠ 0 → j ≠ k →
      ∃ e : Ω ≃ᵐ Ω, MeasurePreserving e μ μ ∧
        ∀ᵐ ω ∂μ, Reflected (runData t center lut setup seed src.draw) i j k ω (e ω)) :
    μ.real {ω | Native.execute (t.library stock) (setup (seed ω)) center
      (values (src.draw ω)) lut ≠ bit} ≤ 1 / 2^40 := by
  let r := runData t center lut setup seed src.draw
  have hf (i : Step) (j : Fin 1025) : Measurable (field r i j) := by
    let f := fun a : A × WordTape stock =>
      (path (backend t) (bounded t) center lut (setup a.1) (values a.2)).term (i,j)
    exact seed_word_measurable f hs hd
  refine stock40 t rows src seed hs.aemeasurable hi setup hw hm
    (PairLaw.moments (PairLaw.ofReflection hf ?_))
  intro i j k hjk
  by_cases h : i.val = 0
  · refine ⟨MeasurableEquiv.refl Ω, MeasurePreserving.id μ, ?_⟩
    filter_upwards with ω
    refine ⟨rfl,rfl,Or.inl ?_⟩
    change field r i j.succ ω = -field r i j.succ ω
    have h0 : field r i j.succ ω = 0 := first_mask t center lut (setup (seed ω)) (values (src.draw ω)) i h j
    rw [h0, neg_zero]
  exact hp i j k h hjk

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Projected
