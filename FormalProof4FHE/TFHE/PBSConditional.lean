module

public import FormalProof4FHE.TFHE.PBSProbability

@[expose] public section

/-!
# Conditional concentration of bounded rounding terms

This variant replaces a worst-case sum of absolute rounding errors by a
conditional mean bound for each signed contribution. The centered remainder
gets a Hoeffding bound from its range. Row-noise and rounding histories are
separate, so they may be correlated.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem conditionalHoeffding (hm : m ≤ mΩ)
    {X : Ω → ℝ} {r : ℝ} (hmeas : Measurable X) (hr : 0 ≤ r)
    (hbound : ∀ ω, |X ω| ≤ r)
    (hzero : ∀ᵐ ω ∂(μ.trim hm), ∫ y, X y ∂(condExpKernel μ m ω) = 0) :
    HasCondSubgaussianMGF m hm X (sqProxy r) μ := by
  have hi (ν : Measure Ω) : ∀ᵐ ω ∂ν, X ω ∈ Set.Icc (-r) r :=
    Filter.Eventually.of_forall fun ω => abs_le.mp (hbound ω)
  have heq : (‖r - -r‖₊ / 2)^2 = sqProxy r := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
      coe_sqProxy, Real.norm_of_nonneg (by linarith : 0 ≤ r - -r)]
    ring
  constructor
  · intro t
    rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hmeas.aemeasurable (hi μ)
  · filter_upwards [hzero] with ω hω
    rw [← heq]
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      hmeas.aemeasurable (hi _) hω).mgf_le

variable {ι : Type*} [Fintype ι]

/-- Sum of the terms revealed before step k in the given order. -/
def prior (order : Fin (Fintype.card ι) ≃ ι) (z : ι → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, if h : j < Fintype.card ι then z (order ⟨j,h⟩) ω else 0

def CenteredGiven (hm : m ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂(μ.trim hm), ∫ y, X y ∂(condExpKernel μ m ω) = 0

/-- The order can be chosen to match the available conditional-mean argument.
A history must determine the previous centered sum and the current forecast.
The forecast error is required to have zero conditional mean. -/
structure MeanLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ι → Ω → ℝ) (d : ℝ) where
  order : Fin (Fintype.card ι) ≃ ι
  forecast : ι → Ω → ℝ
  small : ∀ i ω, |forecast i ω| ≤ d
  measurable : ∀ i, Measurable (z i)
  history : ∀ j : Fin (Fintype.card ι), ∃ (m : MeasurableSpace Ω) (hm : m ≤ mΩ),
    Measurable[m] (prior order (z - forecast) j.val) ∧
    Measurable[m] (forecast (order j)) ∧
    CenteredGiven (mΩ := mΩ) hm μ ((z - forecast) (order j))

variable {z : ι → Ω → ℝ} {d r : ℝ}

def MeanLaw.fluctuation (l : MeanLaw μ z d) (ω : Ω) : ℝ :=
  ∑ i, (z i ω - l.forecast i ω)

theorem MeanLaw.drift (l : MeanLaw μ z d) (ω : Ω) :
    |(∑ i, z i ω) - l.fluctuation ω| ≤ Fintype.card ι * d := by
  rw [fluctuation, Finset.sum_sub_distrib, sub_sub_cancel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => l.small i ω))

theorem MeanLaw.concentration (l : MeanLaw μ z d) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hz : ∀ i ω, |z i ω| ≤ r) :
    HasSubgaussianMGF l.fluctuation (Fintype.card ι * sqProxy (r+d)) μ := by
  let w : Walk μ (Fintype.card ι) 0 (sqProxy (r+d)) := {
    partialSum := prior l.order (z - l.forecast)
    initial := by
      have he : prior l.order (z - l.forecast) 0 = fun _ => 0 := by funext; simp [prior]
      rw [he]
      exact HasSubgaussianMGF.fun_zero
    increment := by
      intro j hj
      let k : Fin (Fintype.card ι) := ⟨j,hj⟩
      obtain ⟨m, hm, hsum, hp, hzero⟩ := l.history k
      let _ : MeasurableSpace Ω := mΩ
      refine ⟨m, hm, hsum, ?_⟩
      have he : prior l.order (z - l.forecast) (j+1) -
          prior l.order (z - l.forecast) j = (z - l.forecast) (l.order k) := by
        funext ω
        simp [prior, Finset.sum_range_succ, hj, k]
      rw [he]
      apply conditionalHoeffding hm _ (add_nonneg hr hd) _ hzero
      · exact (l.measurable _).sub (hp.mono hm le_rfl)
      · intro ω
        exact (abs_sub _ _).trans (add_le_add (hz _ ω) (l.small _ ω))
  }
  have h := w.finish
  have he : w.partialSum (Fintype.card ι) = l.fluctuation := by
    funext ω
    change prior l.order (z - l.forecast) (Fintype.card ι) ω = _
    unfold prior
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv l.order _ _ (fun i => by simp [i.isLt])
  rwa [he, zero_add] at h

variable {p : Params} {u bits : ℕ} {caps : MeanCaps}

/-- Local conditional mean obligations in the low and high torus units.
We allow any order for each family and impose no relationship between
the two orders or with the row-error history. -/
structure MeanModel (m : NoiseModel p u μ) (caps : MeanCaps) where
  mask : MeanLaw μ (fun i ω => (m.addr ω).term i) ((caps.low : ℝ) / 2^p.lowBits)
  coeff : MeanLaw μ (fun i ω => (m.rotation ω).term i) ((caps.high : ℝ) / 2^32)

theorem addressDrift_le {m : NoiseModel p u μ} (l : MeanModel m caps) (ω : Ω) :
    |m.addressError ω - m.ks.partialSum (ksTerms p) ω - l.mask.fluctuation ω| ≤
      (addressDrift p caps : ℝ) := by
  have h := l.mask.drift ω
  rw [Fintype.card_fin] at h
  unfold NoiseModel.addressError addressDrift
  push_cast
  rw [add_sub_cancel_left, add_sub_assoc, ← sub_add_sub_cancel (modSwitchError (m.addr ω))
    (∑ i, (m.addr ω).term i) (l.mask.fluctuation ω)]
  exact ((abs_add_le _ _).trans (add_le_add (switchError_le (m.iks ω))
    ((abs_add_le _ _).trans (add_le_add (modSwitch_remainder (m.addr ω)) h)))).trans_eq (by ring)

theorem outputDrift_le {m : NoiseModel p u μ} (l : MeanModel m caps) (ω : Ω) :
    |m.outputError ω - m.br.partialSum (brTerms p) ω - l.coeff.fluctuation ω| ≤
      (outputDrift p u caps : ℝ) := by
  have h := l.coeff.drift ω
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  push_cast at h
  unfold NoiseModel.outputError outputDrift
  push_cast
  rw [add_sub_cancel_left, ← sub_add_sub_cancel (rotationError (m.rotation ω))
    (∑ i, (m.rotation ω).term i) (l.coeff.fluctuation ω)]
  exact ((abs_add_le _ _).trans (add_le_add (rotation_remainder (m.rotation ω)) h)).trans_eq
    (by ring)

omit [StandardBorelSpace Ω] in
private theorem splitBound {radius vx vy : ℚ} {x y : ℝ≥0} {X Y E : Ω → ℝ}
    (ok : splitFits bits radius vx vy = true)
    (hvx : (x : ℝ) = vx) (hvy : (y : ℝ) = vy)
    (hx : HasSubgaussianMGF X x μ) (hy : HasSubgaussianMGF Y y μ)
    (hd : ∀ ω, |E ω - X ω - Y ω| ≤ (radius : ℝ)) :
    μ.real {ω | 1/8 ≤ |E ω|} ≤ 1 / 2^(bits + 1) := by
  rw [splitFits, Bool.and_eq_true] at ok
  let D := fun ω => E ω - X ω - Y ω
  have hD : ∀ ω, |D ω| ≤ (radius : ℝ) := hd
  have ha := bothSigns ok.1 (by change (2:ℝ)^2 * (x:ℝ) = _; rw [hvx]; push_cast; ring)
    (hx.const_mul 2) hD
  have hb := bothSigns ok.2 (by change (2:ℝ)^2 * (y:ℝ) = _; rw [hvy]; push_cast; ring)
    (hy.const_mul 2) hD
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add ha hb).trans ?_))
  · intro ω hw
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, abs_lt, D] at h
    change 1/8 ≤ |E ω| at hw
    rcases le_abs.mp hw with h' | h' <;> linarith
  · rw [pow_add _ (bits+1) 2]
    exact le_of_eq (by ring)

/-- The total probability of exhausting either decoding margin. -/
theorem safeMeans (ok : checkMeans p bits u caps = true)
    (m : NoiseModel p u μ) (l : MeanModel m caps) :
    μ.real {ω | 1/8 ≤ |m.addressError ω| ∨ 1/8 ≤ |m.outputError ω|} ≤ 1 / 2^bits := by
  simp only [checkMeans, Bool.and_eq_true] at ok
  have ha : μ.real {ω | 1/8 ≤ |m.addressError ω|} ≤ 1 / 2^(bits + 1) := by
    have hs := l.mask.concentration (r := (halfStep (p.lowBits - 11) : ℝ) / 2 / 2^p.lowBits)
      (by positivity) (by positivity) (fun i ω => (m.addr ω).term_le i)
    refine splitBound ok.1.2 ?_ ?_ m.ks.finish hs (addressDrift_le l)
    · rw [NNReal.coe_add, NNReal.coe_mul, m.input_eq]; simp [addressProxy]
    · rw [NNReal.coe_mul, coe_sqProxy, Fintype.card_fin]
      unfold addressSpread
      push_cast
      ring
  have hb : μ.real {ω | 1/8 ≤ |m.outputError ω|} ≤ 1 / 2^(bits + 1) := by
    have hs := l.coeff.concentration
      (r := (halfStep (32 - p.levels * p.bgBits) : ℝ) / 2^32)
      (by positivity) (by positivity) (fun i ω => (m.rotation ω).term_le i)
    refine splitBound ok.2 ?_ ?_ m.br.finish hs (outputDrift_le l)
    · rw [NNReal.coe_add, NNReal.coe_mul]; simp [outputProxy]
    · rw [NNReal.coe_mul, coe_sqProxy, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      unfold outputSpread
      push_cast
      ring
  refine (measureReal_union_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Conditional guarantee for the variant that uses mean caps. -/
theorem soundMeans (ok : checkMeans p bits u caps = true)
    (m : NoiseModel p u μ) (l : MeanModel m caps) (message : Ω → Bool) :
    μ.real {ω | bootstrap (message ω) (m.addressError ω) (m.outputError ω) ≠ message ω}
      ≤ 1 / 2^bits := by
  refine (measureReal_mono ?_).trans (safeMeans ok m l)
  intro ω hw
  by_contra h
  simp only [Set.mem_ofPred_eq, not_or, not_le] at h
  exact hw (bootstrap_correct _ h.1 h.2)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
