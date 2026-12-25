module

public import FormalProof4FHE.TFHE.PBSWordLaw
public import FormalProof4FHE.TFHE.PBSProjectedCheck
public import FormalProof4FHE.TFHE.PBSLookup

@[expose] public section

/-! A stock PBS certificate using second moments of whole signed projections.
The exponential test sees past absolute projection errors. It does not
condition on individual digits or require independence between coefficients. -/

open MeasureTheory ProbabilityTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Projected

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {z : Fin n → Ω → ℝ}

def total (z : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, if h : i < n then |z ⟨i,h⟩ ω| else 0

def weight (z : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (510 * total z k ω)

/-- The q's are deterministic, in squared turns. It suffices that the
conditional second moment given the previous absolute total is ≤ q i.
Only the single indicated test function of that history is required. -/
structure Moments (μ : Measure Ω) (z : Fin n → Ω → ℝ) where
  measurable : ∀ i, Measurable (z i)
  q : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ q i
  budget : ∑ i, q i ≤ 630 * 1156 / 2^38
  step : ∀ i, (∫ ω, weight z i.val ω * (z i ω)^2 ∂μ) ≤
    q i * ∫ ω, weight z i.val ω ∂μ

private theorem exp_step {x : ℝ} (h : |x| ≤ 1/510) :
    Real.exp (510 * |x|) ≤ 1 + 1/72 + 4941900*x^2 := by
  have h1 : abs (510 * |x|) ≤ 1 := by rw [abs_mul, abs_abs]; norm_num; linarith
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
  nlinarith [sq_nonneg (18360 * |x| - 1), sq_abs x]

theorem integrable_weight (hm : ∀ i, Measurable (z i))
    (hz : ∀ i ω, |z i ω| ≤ 1/510) (k : ℕ) : Integrable (weight z k) μ := by
  have ht : Measurable (total z k) := by
    unfold total
    apply Finset.measurable_fun_sum
    intro j _
    by_cases h : j < n
    · simp only [dite_eq_left h]
      exact continuous_abs.measurable.comp (hm _)
    · simp only [dite_eq_right h]
      exact measurable_const
  refine Integrable.of_bound (by unfold weight; fun_prop) (Real.exp (510 * (k:ℝ))) ?_
  filter_upwards with ω
  rw [weight, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  gcongr
  calc
    total z k ω ≤ ∑ _ ∈ Finset.range k, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (hz _ ω).trans (by norm_num)
      · norm_num
    _ = _ := by simp

theorem weighted_integrable (hm : ∀ i, Measurable (z i))
    (hz : ∀ i ω, |z i ω| ≤ 1/510) (i : Fin n) :
    Integrable (fun ω => weight z i.val ω * (z i ω)^2) μ := by
  have hw := integrable_weight (μ := μ) hm hz i.val
  refine hw.mono' (by have := hm i; fun_prop) ?_
  filter_upwards with ω
  rw [weight, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (by nlinarith [sq_abs (z i ω), hz i ω, abs_nonneg (z i ω)])

/-- A sufficient local hypothesis. Any history that reveals the preceding
absolute total can be used. No conditional centering is needed. -/
def Moments.ofConditional (hm : ∀ i, Measurable (z i))
    (hz : ∀ i ω, |z i ω| ≤ 1/510) (q : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ q i) (hb : ∑ i, q i ≤ 630 * 1156 / 2^38)
    (hc : ∀ i : Fin n, ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧
      Measurable[m] (total z i.val) ∧
      ∀ᵐ ω ∂μ, (μ[fun y => (z i y)^2 | m]) ω ≤ q i) :
    Moments μ z where
  measurable := hm
  q := q
  nonneg := hn
  budget := hb
  step i := by
    obtain ⟨m,hle,ht,hq⟩ := hc i
    let _ : MeasurableSpace Ω := mΩ
    let w := weight z i.val
    let g := fun ω => (z i ω)^2
    have hg : Integrable g μ := by
      refine Integrable.of_bound (by unfold g; have := hm i; fun_prop) 1 ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (z i ω), hz i ω, abs_nonneg (z i ω)]
    have hwm : StronglyMeasurable[m] w :=
      (measurable_const.mul ht).exp.stronglyMeasurable
    have he := condExp_mul_of_stronglyMeasurable_left hwm
      (show Integrable (w * g) μ from weighted_integrable hm hz i) hg
    change (∫ ω, (w * g) ω ∂μ) ≤ _
    rw [← integral_condExp hle, integral_congr_ae he, ← integral_const_mul]
    apply integral_mono_ae (integrable_condExp.congr he)
      ((integrable_weight hm hz i.val).const_mul _)
    filter_upwards [hq] with ω h
    exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private theorem mgf (l : Moments μ z) (hz : ∀ i ω, |z i ω| ≤ 1/510)
    (k : ℕ) (hk : k ≤ n) :
    (∫ ω, weight z k ω ∂μ) ≤ Real.exp
      (∑ j ∈ Finset.range k, if h : j < n then 1/72 + 4941900*l.q ⟨j,h⟩ else 0) := by
  induction k with
  | zero => simp [weight, total]
  | succ k ih =>
    have h : k < n := hk
    let i : Fin n := ⟨k,h⟩
    have hw := integrable_weight (μ := μ) l.measurable hz k
    have hi := weighted_integrable (μ := μ) l.measurable hz i
    rw [Finset.sum_range_succ, dite_eq_left h, Real.exp_add]
    calc
      _ ≤ ∫ ω, ((1+1/72) * weight z k ω +
          4941900 * (weight z k ω * (z i ω)^2)) ∂μ := by
        refine integral_mono (integrable_weight l.measurable hz _)
          ((hw.const_mul _).add (hi.const_mul _)) ?_
        intro ω
        have he : weight z (k+1) ω = weight z k ω * Real.exp (510 * |z i ω|) := by
          simp only [weight, total, Finset.sum_range_succ, dite_eq_left h, mul_add, Real.exp_add, i]
        change weight z (k+1) ω ≤ _
        rw [he]
        exact (mul_le_mul_of_nonneg_left (exp_step (hz i ω)) (Real.exp_pos _).le).trans_eq (by unfold weight; ring)
      _ ≤ (∫ ω, weight z k ω ∂μ) * (1/72 + 4941900*l.q i + 1) := by
        rw [integral_add (hw.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
        linarith only [show (∫ ω, weight z k ω * (z i ω)^2 ∂μ) ≤
          l.q i * ∫ ω, weight z k ω ∂μ from l.step i]
      _ ≤ _ := mul_le_mul (ih h.le) (Real.add_one_le_exp _)
        (by have := l.nonneg i; positivity) (Real.exp_pos _).le


theorem concentration (hn : n ≤ 630) (l : Moments μ z)
    (hz : ∀ i ω, |z i ω| ≤ 1/510) :
    μ.real {ω | 1/10 ≤ |∑ i, z i ω|} ≤ 1 / 2^42 := by
  have h := mgf l hz n le_rfl
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [Fin.isLt, dite_eq_left, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h1 : (∫ ω, weight z n ω ∂μ) ≤ Real.exp (51 - (42:ℕ)*Real.log 2) := by
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hn' : (n:ℝ) ≤ 630 := by exact_mod_cast hn
    push_cast
    linarith [Real.log_two_lt_d9, l.budget]
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h1
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
    (integrable_weight (μ := μ) l.measurable hz n) (Real.exp 51)
  apply le_of_mul_le_mul_left _ (Real.exp_pos 51)
  rw [← mul_div_assoc, mul_one]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (hm.trans h1)
  intro ω hω
  change 1/10 ≤ |∑ i, z i ω| at hω
  change Real.exp 51 ≤ Real.exp (510 * total z n ω)
  apply Real.exp_le_exp.mpr
  unfold total
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.isLt, dite_eq_left]
  linarith [hω.trans (Finset.abs_sum_le_sum_abs _ _)]


variable {p : Params} {u : ℕ}

theorem mask_le (a : AddressData p) (ok : maskOK p (List.ofFn a.mask) = true) :
    |∑ i, a.term i| ≤ 1/16 := by
  simp only [maskOK, Bool.and_eq_true, decide_eq_true_eq, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply] at ok
  have hs : 8 * (∑ i, (a.res i).natAbs) ≤ 2^p.lowBits := ok.2
  have hr : 8 * (∑ i, |(a.res i : ℝ)|) ≤ (2:ℝ)^p.lowBits := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr hs
    push_cast at hc
    have he (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simpa only [he] using hc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i) : |a.term i| = (1/2) * |(a.res i : ℝ)| / 2^p.lowBits := by
    unfold AddressData.term
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^p.lowBits)]
    split <;> norm_num
  simp_rw [he]
  rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by positivity)]
  linarith

def projection (r : Ω → RotationData p u) (i : Fin p.n) (ω : Ω) : ℝ :=
  ∑ j : Fin 1025, (r ω).term (i,j)

omit [MeasurableSpace Ω] in
theorem small (ok : check p u = true) (r : Ω → RotationData p u)
    (i : Fin p.n) (ω : Ω) : |projection r i ω| ≤ 1/510 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := (Rat.cast_le (K := ℝ)).mpr ok.1.1.2.2
  push_cast at h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j _ => (r ω).term_le (i,j))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
  exact_mod_cast h

variable [StandardBorelSpace Ω]

theorem rows_restricted {bits : ℕ} {allowance radius : ℚ} (haOK : fits bits (lowRadius p) (addressProxy p) = true)
    (good : Ω → Prop)
    (m : NoiseModel p u μ)
    (mask : ∀ ω, maskOK p (List.ofFn (m.addr ω).mask) = true)
    (hout : μ.real {ω | 1/8 - (outputBudget p u allowance radius : ℝ) ≤
      |m.br.partialSum (brTerms p) ω| ∧ good ω} ≤ 1/2^(bits+2) + 1/2^(bits+2))
    : μ.real {ω | (1/8 ≤ |m.addressError ω| ∨ (radius:ℝ) ≤ |m.outputError ω|) ∧
      |∑ i, projection m.rotation i ω| < (allowance:ℝ) ∧ good ω} ≤ 1 / 2^bits := by
  have ha : μ.real {ω | 1/8 ≤ |m.addressError ω|} ≤
      1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
    unfold NoiseModel.addressError
    refine bothSigns haOK ?_ m.ks.finish ?_
    · rw [NNReal.coe_add, NNReal.coe_mul, m.input_eq]; simp [addressProxy]
    intro ω
    unfold lowRadius
    push_cast
    refine (abs_add_le _ _).trans (add_le_add (switchError_le _) ?_)
    have h := add_le_add (modSwitch_remainder (m.addr ω)) (mask_le _ (mask ω))
    have ht := abs_add_le (modSwitchError (m.addr ω) - ∑ i, (m.addr ω).term i) (∑ i, (m.addr ω).term i)
    rw [sub_add_cancel] at ht
    exact ht.trans h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ha hout).trans (by rw [pow_add]; exact le_of_eq (by ring))))
  rintro ω ⟨h|h,he,hg⟩
  · exact Or.inl h
  refine Or.inr ⟨?_,hg⟩
  have h1 := rotation_remainder (m.rotation ω)
  rw [Fintype.sum_prod_type] at h1
  change |rotationError (m.rotation ω) - ∑ i, projection m.rotation i ω| ≤ _ at h1
  unfold outputBudget
  push_cast
  unfold NoiseModel.outputError at h
  have h2 := abs_sub_abs_le_abs_sub (rotationError (m.rotation ω)) (∑ i, projection m.rotation i ω)
  linarith [abs_add_le (m.br.partialSum (brTerms p) ω) (rotationError (m.rotation ω))]

theorem rows_at {bits : ℕ} {allowance radius : ℚ} (haOK : fits bits (lowRadius p) (addressProxy p) = true)
    (hoOK : fits bits (outputBudget p u allowance radius) (outputProxy p) = true)
    (m : NoiseModel p u μ)
    (mask : ∀ ω, maskOK p (List.ofFn (m.addr ω).mask) = true)
    : μ.real {ω | (1/8 ≤ |m.addressError ω| ∨ (radius:ℝ) ≤ |m.outputError ω|) ∧
      |∑ i, projection m.rotation i ω| < (allowance:ℝ)} ≤ 1 / 2^bits := by
  have hv : ((0 + brTerms p * sqProxy ((maxDigit p : ℝ) * p.bkSD) : NNReal) : ℝ) =
      outputProxy p := by
    rw [NNReal.coe_add, NNReal.coe_mul]; simp [outputProxy]
  have hc := oneSide hoOK hv m.br.finish
  have hd := oneSide hoOK hv m.br.finish.neg
  refine (measureReal_mono ?_).trans
    (rows_restricted (allowance := allowance) (radius := radius) haOK (fun _ => True) m mask ?_)
  · exact fun _ h => ⟨h.1,h.2,trivial⟩
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hc hd))
  exact fun _ h => le_abs.mp h.1

theorem rows_only (ok : check p u = true) (m : NoiseModel p u μ)
    (mask : ∀ ω, maskOK p (List.ofFn (m.addr ω).mask) = true)
    : μ.real {ω | (1/8 ≤ |m.addressError ω| ∨ 1/8 ≤ |m.outputError ω|) ∧
      |∑ i, projection m.rotation i ω| < 1/10} ≤ 1 / 2^42 := by
  simp only [check, Bool.and_eq_true] at ok
  have ho : fits 42 (outputBudget p u (1/10) (1/8)) (outputProxy p) = true := by
    simpa only [outputBudget, sub_self, add_zero, highRadius] using ok.2
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using rows_at ok.1.2 ho m mask

theorem safe (ok : check p u = true) (m : NoiseModel p u μ)
    (mask : ∀ ω, maskOK p (List.ofFn (m.addr ω).mask) = true)
    (l : Moments μ (projection m.rotation)) :
    μ.real {ω | 1/8 ≤ |m.addressError ω| ∨ 1/8 ≤ |m.outputError ω|} ≤ 1 / 2^41 := by
  have hn := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hn
  have hb := concentration hn.1.1.2.1 l (small ok _)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rows_only ok m mask) hb).trans (by norm_num)))
  intro ω h
  exact (lt_or_ge |∑ i, projection m.rotation i ω| (1/10)).imp (fun he => ⟨h,he⟩) id

open Words

/-- The switched mask is unchanged by the plaintext and every error draw.
Only bodies change. -/
theorem fixed_mask (s : Setup p) (center : ℤ) (x : Errors p) :
    (s.address center x).mask = (s.address 0 0).mask := by
  funext i
  change s.switchedState center x (switched p) (some i) = s.switchedState 0 0 (switched p) (some i)
  generalize switched p = k
  induction k with
  | zero => simp only [Setup.switchedState, states, lowInput, Setup.input]
  | succ k ih =>
    unfold Setup.switchedState at *
    rw [states, states]
    split
    · simp only [switchUpdate, Setup.rows] at ih ⊢
      rw [ih]
    · exact ih

def maskPass (s : Setup p) := maskOK p (List.ofFn (s.address 0 0).mask)

variable {lut : LUT} {center : ℤ} {bit : Bool}

theorem sampled (ok : check p u = true) (hp : valid p = true)
    (v : InputLaw p) (rows : RowLaws p) (s : Setup p) (f : Backend p)
    (hu : Bounded s f u) (hw : Window lut center bit) (mask : maskPass s = true)
    (l : Moments (samplingLaw p v.measure rows)
      (projection (s.run f center lut v hp hu rows).noise.rotation)) :
    (samplingLaw p v.measure rows).real {x | s.evaluate f center (words x) lut ≠ bit} ≤ 1 / 2^41 := by
  let t := s.run f center lut v hp hu rows
  refine ((t.toLookup hp).bound (out := fun _ => bit) hp (fun _ => hw)).trans
    (safe ok t.noise ?_ l)
  intro x
  change maskOK p (List.ofFn (s.address center (words x)).mask) = true
  rw [fixed_mask]
  exact mask


end

noncomputable section

open Words
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : Params} {u : ℕ} {lut : LUT} {center : ℤ} {bit : Bool}

def residual (s : Setup p) (i : Fin p.n) : ℝ :=
  ((s.address 0 0).res i).natAbs

/-- Only the absolute low mask residuals have to be independent here.
Uniform five-bit residuals have mean absolute value eight. -/
structure MaskLaw (μ : Measure Ω) (s : Ω → Setup p) : Prop where
  measurable : ∀ i, AEMeasurable (fun ω => residual (s ω) i) μ
  independent : iIndepFun (fun i ω => residual (s ω) i) μ
  mean : ∀ i, (∫ ω, residual (s ω) i ∂μ) ≤ 8

theorem mask_tail (hn : p.n = 630) (hl : p.lowBits = 16)
    {s : Ω → Setup p} (law : MaskLaw μ s) :
    μ.real {ω | maskPass (s ω) ≠ true} ≤ 1 / 2^41 := by
  let X := fun i ω => residual (s ω) i
  have hI := law.independent.comp (fun i (x : ℝ) => x - ∫ ω, X i ω ∂μ)
    (fun _ => by fun_prop)
  have hB (i : Fin p.n) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) 16 := by
    filter_upwards with ω
    have he (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    unfold X residual
    rw [he]
    refine ⟨abs_nonneg _, (roundingError_le _ _).trans ?_⟩
    norm_num [hl,halfStep]
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hI
    (s := Finset.univ) (c := fun _ => (‖(16:ℝ) - 0‖₊ / 2)^2)
    (fun i _ => hasSubgaussianMGF_of_mem_Icc (law.measurable i) (hB i))
    (show (0:ℝ) ≤ 3152 by norm_num)
  refine (measureReal_mono ?_).trans (h.trans ?_)
  · intro ω hw
    simp only [Set.mem_ofPred_eq, ne_eq, maskPass, maskOK, List.length_ofFn, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq, List.map_ofFn, List.sum_ofFn, Function.comp_apply] at hw
    have hh : 2^p.lowBits < 8 * ∑ i, ((s ω).address 0 0 |>.res i).natAbs := lt_of_not_ge hw
    have hc := (Nat.cast_lt (α := ℝ)).mpr hh
    push_cast at hc
    rw [hl] at hc
    change (2:ℝ)^16 < 8 * ∑ i, X i ω at hc
    have hq := Finset.sum_le_sum (s := Finset.univ) (fun i _ => law.mean i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hq
    change (3152:ℝ) ≤ ∑ i, (X i ω - ∫ y, X i y ∂μ)
    rw [Finset.sum_sub_distrib]
    unfold X at *
    norm_num [hn] at hq
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hn, nsmul_eq_mul]
    rw [show (2:ℝ)^41 = Real.exp ((41:ℕ)*Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)],
      one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    norm_num [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
    linarith [Real.log_two_lt_d9]


variable {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]

def path (f : Setup p → Backend p) (hu : ∀ s, Bounded s (f s) u)
    (center : ℤ) (lut : LUT) (s : Setup p) (x : Errors p) :=
  (s.rotation (f s) center x lut (hu s)).data

/-- Average the row bound over all setups before charging the projection
and mask events. The latter two bounds are on the joint experiment. -/
theorem random_of_bounds (ok : check p u = true) (hp : valid p = true)
    (v : InputLaw p) (rows : RowLaws p) (src : WordSource μ v.measure rows)
    (seed : Ω → A) (hs : AEMeasurable seed μ) (hi : IndepFun seed src.draw μ)
    (setup : A → Setup p) (f : Setup p → Backend p) (hu : ∀ s, Bounded s (f s) u)
    (hw : Window lut center bit)
    (hm : μ.real {ω | maskPass (setup (seed ω)) ≠ true} ≤ 1 / 2^41)
    (hz : μ.real {ω | 1/10 ≤ |∑ i, ∑ j : Fin 1025,
      (path f hu center lut (setup (seed ω)) (values (src.draw ω))).term (i,j)|} ≤ 1 / 2^42) :
    μ.real {ω | (setup (seed ω)).evaluate (f (setup (seed ω))) center
      (values (src.draw ω)) lut ≠ bit} ≤ 1 / 2^40 := by
  let event (s : Setup p) (x : Errors p) := maskPass s = true ∧
    s.evaluate (f s) center x lut ≠ bit ∧
    |∑ i, ∑ j : Fin 1025, (path f hu center lut s x).term (i,j)| < 1/10
  have hr := src.randomSetup (bits := 42) seed hs hi setup event
  have he : ∀ s, (samplingLaw p v.measure rows).real
      {x | event s (words x)} ≤ 1 / 2^42 := by
    intro s
    by_cases h : maskPass s = true
    · let t := s.run (f s) center lut v hp (hu s) rows
      have hm' : ∀ x, maskOK p (List.ofFn (t.noise.addr x).mask) = true := by
        intro x
        change maskOK p (List.ofFn (s.address center (words x)).mask) = true
        rw [fixed_mask]
        exact h
      refine (measureReal_mono ?_).trans (rows_only ok t.noise hm')
      rintro x ⟨_,bad,hx⟩
      refine ⟨?_,hx⟩
      by_contra! hgood
      exact bad ((t.toLookup hp).correct hp x hw hgood.1 hgood.2)
    · simp [event, h]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hm ((measureReal_union_le _ _).trans
      (add_le_add (hr he) hz))).trans (by norm_num)))
  intro ω bad
  by_cases h : maskPass (setup (seed ω)) = true
  · right
    by_cases hx : |∑ i, ∑ j : Fin 1025, (path f hu center lut (setup (seed ω))
        (values (src.draw ω))).term (i,j)| < 1/10
    · exact Or.inl ⟨h,bad,hx⟩
    · exact Or.inr (not_lt.mp hx)
  · exact Or.inl h

/-- The moment conditions are one way to supply the two joint bounds. -/
theorem random (ok : check p u = true) (hp : valid p = true)
    (hn : p.n = 630) (hl : p.lowBits = 16)
    (v : InputLaw p) (rows : RowLaws p) (src : WordSource μ v.measure rows)
    (seed : Ω → A) (hs : AEMeasurable seed μ) (hi : IndepFun seed src.draw μ)
    (setup : A → Setup p) (f : Setup p → Backend p) (hu : ∀ s, Bounded s (f s) u)
    (hw : Window lut center bit) (hm : MaskLaw μ (setup ∘ seed))
    (l : Moments μ (projection (fun ω =>
      path f hu center lut (setup (seed ω)) (values (src.draw ω))))) :
    μ.real {ω | (setup (seed ω)).evaluate (f (setup (seed ω))) center
      (values (src.draw ω)) lut ≠ bit} ≤ 1 / 2^40 := by
  exact random_of_bounds ok hp v rows src seed hs hi setup f hu hw
    (mask_tail hn hl hm) (concentration hn.le l (small ok _))

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Projected
