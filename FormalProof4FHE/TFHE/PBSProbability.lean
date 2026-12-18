module

public import FormalProof4FHE.TFHE.PBSRounding
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Conditional correctness of the rational tail checker

A row contributes an error with a conditional sub-Gaussian proxy. The
conditioning must see the current partial sum. No independence between
the two decision points or between the deterministic and random parts
is required. All rounding data may depend on the entire random tape.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

/-- Signed representative of a normalized torus phase. -/
def signedPhase (x : ℝ) : ℝ := x - ⌊x + 1/2⌋

def encode (b : Bool) : ℝ := if b then 1/8 else -1/8

/-- The constant positive test vector with negacyclic wraparound yields
the positive value for addresses in [0,1/2). Extraction reads coefficient
zero. The final TLWE sign test is strict. -/
def bootstrap (b : Bool) (addressError coefficientError : ℝ) : Bool :=
  let selected := decide (0 ≤ signedPhase (encode b + addressError))
  decide (0 < signedPhase (encode selected + coefficientError))

theorem unwrapped (b : Bool) (e : ℝ) (he : |e| < 1/8) :
    signedPhase (encode b + e) = encode b + e := by
  have h : ⌊encode b + e + 1/2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    rw [abs_lt] at he
    cases b <;> norm_num [encode] <;> constructor <;> linarith
  rw [signedPhase, h, Int.cast_zero, sub_zero]

theorem bootstrap_correct (b : Bool) {a c : ℝ} (ha : |a| < 1/8) (hc : |c| < 1/8) :
    bootstrap b a c = b := by
  have hs : decide (0 ≤ signedPhase (encode b + a)) = b := by
    rw [unwrapped b a ha]
    rw [abs_lt] at ha
    cases b <;> simp [encode] <;> linarith
  unfold bootstrap
  rw [hs]
  dsimp only
  rw [unwrapped b c hc]
  rw [abs_lt] at hc
  cases b <;> simp [encode] <;> linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Rational comparison implies the analytic bound for either sign. -/
theorem oneSide {bits : ℕ} {radius proxy : ℚ} {v : ℝ≥0} {X : Ω → ℝ}
    (ok : fits bits radius proxy = true) (hv : (v : ℝ) = proxy)
    (hx : HasSubgaussianMGF X v μ) :
    μ.real {ω | 1/8 - (radius : ℝ) ≤ X ω} ≤ 1 / 2^(bits + 2) := by
  unfold fits at ok
  obtain ⟨_, hr, hp, ht⟩ := of_decide_eq_true ok
  have hr' : (radius : ℝ) < 1/8 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hr
  have hp' : 0 < (proxy : ℝ) := by exact_mod_cast hp
  have ht' : 2 * (proxy : ℝ) * (((bits : ℝ) + 2) * (logTwoUpper : ℝ)) ≤
      (1/8 - (radius : ℝ))^2 := by
    have aux := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at aux
    exact aux
  have hlog : Real.log 2 ≤ (logTwoUpper : ℝ) := by
    refine Real.log_two_lt_d9.le.trans ?_
    norm_num [logTwoUpper]
  have hle : (((bits + 2 : ℕ) : ℝ) * Real.log 2) ≤
      (1/8 - (radius : ℝ))^2 / (2 * proxy) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2 * proxy)).mpr
    rw [mul_comm _ (2 * (proxy : ℝ))]
    push_cast
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)).trans ht'
  refine (hx.measure_ge_le (sub_nonneg.mpr hr'.le)).trans ?_
  rw [hv, neg_div, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have he : (2 : ℝ)^(bits + 2) = Real.exp (((bits+2 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [he]
  exact Real.exp_le_exp.mpr hle

variable [IsProbabilityMeasure μ]

theorem bothSigns {bits : ℕ} {radius proxy : ℚ} {v : ℝ≥0} {X D : Ω → ℝ}
    (ok : fits bits radius proxy = true) (hv : (v : ℝ) = proxy)
    (hx : HasSubgaussianMGF X v μ) (hd : ∀ ω, |D ω| ≤ (radius : ℝ)) :
    μ.real {ω | 1/8 ≤ |X ω + D ω|} ≤ 1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (oneSide ok hv hx) (oneSide ok hv hx.neg)))
  intro ω h
  change 1/8 ≤ |X ω + D ω| at h
  have h' : 1/8 - (radius : ℝ) ≤ |X ω| := by
    linarith [abs_add_le (X ω) (D ω), hd ω]
  exact le_abs.mp h'

variable [StandardBorelSpace Ω]

/-- Partial sums of signed, digit-weighted row errors. Each step may
condition on a different history, provided that history determines the
preceding sum. Zero lookups can be padded with a zero increment. -/
structure Walk (μ : Measure Ω) [IsProbabilityMeasure μ] (count : ℕ)
    (start step : ℝ≥0) where
  partialSum : ℕ → Ω → ℝ
  initial : HasSubgaussianMGF (partialSum 0) start μ
  increment : ∀ i < count, ∃ (m : MeasurableSpace Ω) (hm : m ≤ mΩ),
    Measurable[m] (partialSum i) ∧
    HasCondSubgaussianMGF m hm (partialSum (i+1) - partialSum i) step μ

theorem Walk.finish {count : ℕ} {start step : ℝ≥0} (w : Walk μ count start step) :
    HasSubgaussianMGF (w.partialSum count) (start + count * step) μ := by
  suffices ∀ i ≤ count, HasSubgaussianMGF (w.partialSum i) (start + i * step) μ from
    this count le_rfl
  intro i
  induction i with
  | zero => simpa using fun _ : 0 ≤ count => w.initial
  | succ i ih =>
    intro hi
    obtain ⟨m, hm, hmeas, hstep⟩ := w.increment i hi
    have h := HasSubgaussianMGF.add_of_hasCondSubgaussianMGF hm
      ((ih (by omega)).trim hm hmeas) hstep
    rw [add_sub_cancel] at h
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h

def sqProxy (s : ℝ) : ℝ≥0 := ⟨s^2, sq_nonneg s⟩
@[simp] theorem coe_sqProxy (s : ℝ) : (sqProxy s : ℝ) = s^2 := rfl

/-- Single PBS model. Bounds on the signed row contributions must hold
conditionally, including after previous rows have been used. -/
structure NoiseModel (p : Params) (fftUnits : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] where
  input : ℝ≥0
  input_eq : (input : ℝ) = p.inputMSE
  ks : Walk μ (ksTerms p) input (sqProxy p.keySD)
  br : Walk μ (brTerms p) 0 (sqProxy ((maxDigit p : ℝ) * p.bkSD))
  iks : Ω → SwitchData p
  addr : Ω → AddressData p
  rotation : Ω → RotationData p fftUnits

variable {p : Params} {u bits : ℕ}

private theorem fits_of_smaller {lo hi proxy : ℚ} (hl : 0 ≤ lo) (h : lo ≤ hi)
    (ok : fits bits hi proxy = true) : fits bits lo proxy = true := by
  unfold fits at *
  obtain ⟨_, hr, hv, ht⟩ := of_decide_eq_true ok
  refine decide_eq_true ⟨hl, h.trans_lt hr, hv, ht.trans ?_⟩
  exact pow_le_pow_left₀ (sub_nonneg.mpr hr.le) (sub_le_sub_left h _) 2

variable {goal : Search.Goal}

private theorem output_le (r : ℚ) (h : goal.allowed = true) : r ≤ goal.output r := by
  cases goal with
  | sign => exact le_rfl
  | renew w d =>
    have hd : 8 < d := of_decide_eq_true h
    exact le_add_of_nonneg_right
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd.le)))

private theorem output_mono {lo hi : ℕ} (hg : goal.allowed = true) (h : lo ≤ hi)
    (ok : fits bits (goal.output (outputRadius p hi)) (outputProxy p) = true) :
    fits bits (goal.output (outputRadius p lo)) (outputProxy p) = true := by
  refine fits_of_smaller (le_trans ?_ (output_le _ hg)) ?_ ok
  · unfold outputRadius
    positivity
  have hm : outputRadius p lo ≤ outputRadius p hi := by
    unfold outputRadius
    gcongr
  cases goal
  · exact hm
  · exact add_le_add_left hm _

/-- Acceptance with the extra input and output reserves also certifies
the unreserved sign test. -/
theorem Search.Goal.sign_ok (ok : goal.check p bits u = true) : Tail.check p bits u = true := by
  simp only [Search.Goal.check, Tail.check, Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨hg,hp⟩,hb⟩,ha⟩,ho⟩ := ok
  refine ⟨⟨⟨hp,hb⟩,fits_of_smaller ?_ ?_ ha⟩, fits_of_smaller ?_ (output_le _ hg) ho⟩
  · unfold addressRadius switchRadius modSwitchRadius
    positivity
  · cases goal
    · exact le_rfl
    · exact le_add_of_nonneg_right (by positivity)
  · unfold outputRadius
    positivity

/-- A smaller input proxy and numerical error allowance preserve acceptance.
With at least one switched digit the address proxy stays strictly positive
even when the incoming proxy is zero. -/
theorem check_mono {v : ℚ} {lo : ℕ} (hk : 0 < ksTerms p)
    (hv : 0 ≤ v) (hi : v ≤ p.inputMSE) (hu : lo ≤ u) (ok : check p bits u = true) :
    check { p with inputMSE := v } bits lo = true := by
  simp only [check, Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨hp,hb⟩,ha⟩,ho⟩ := ok
  refine ⟨⟨⟨?_,hb⟩,?_⟩,output_mono (goal := .sign) rfl hu ho⟩
  · simp only [valid, decide_eq_true_eq] at hp ⊢
    tauto
  have hsd : 0 < p.keySD := by
    unfold valid at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,k,_⟩ := of_decide_eq_true hp
    exact k
  unfold fits addressProxy at ha ⊢
  obtain ⟨hr,hl,_,ht⟩ := of_decide_eq_true ha
  change decide (_ ∧ _ ∧ 0 < v + ksTerms p * p.keySD^2 ∧ _) = true
  refine decide_eq_true ⟨hr,hl,by positivity, le_trans ?_ ht⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (by norm_num))
    (by unfold logTwoUpper; positivity)

/-- The certified input and backend limits characterize the whole set of
acceptable pairs for this fixed profile and failure target. -/
theorem goal_limits_iff {maxUnits : ℕ} (h : limits p bits maxUnits goal = true)
    (v : ℚ) (units : ℕ) :
    goal.check { p with inputMSE := v } bits units = true ↔
      0 ≤ v ∧ v ≤ inputLimit p bits goal ∧ units ≤ maxUnits := by
  simp only [limits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hg,hp⟩, hb, hk, hr, ha, _⟩, hmax⟩, hnext⟩ := h
  have ho : fits bits (goal.output (outputRadius p units)) (outputProxy p) = true ↔ units ≤ maxUnits := by
    refine ⟨fun h' => ?_, fun hu => output_mono hg hu hmax⟩
    by_contra! hn
    have := output_mono hg (Nat.succ_le_of_lt hn) h'
    simp [hnext] at this
  have hvalid : valid { p with inputMSE := v } = true ↔ 0 ≤ v := by
    unfold valid at hp ⊢
    simp only [decide_eq_true_eq] at hp ⊢
    tauto
  have key : 0 < p.keySD := by
    unfold valid at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,k,_⟩ := of_decide_eq_true hp
    exact k
  let c := 2 * (((bits : ℚ)+2) * logTwoUpper)
  have hc : 0 < c := by unfold c logTwoUpper; positivity
  have he (hv : 0 ≤ v) : fits bits (goal.address (addressRadius p)) (v + ksTerms p * p.keySD^2) = true ↔
      v ≤ inputLimit p bits goal := by
    have ht : 0 < v + ksTerms p * p.keySD^2 := by positivity
    unfold fits inputLimit
    rw [decide_eq_true_eq, le_sub_iff_add_le, le_div_iff₀ hc]
    simp only [hr, ha, ht, true_and, c]
    ring_nf
  simp only [Search.Goal.check, Bool.and_eq_true, decide_eq_true_eq, hg, hb, hvalid, and_true, true_and]
  change (0 ≤ v ∧ fits bits (goal.address (addressRadius p)) (v + ksTerms p * p.keySD^2) = true) ∧
    fits bits (goal.output (outputRadius p units)) (outputProxy p) = true ↔ _
  rw [ho, and_assoc]
  exact and_congr_right fun hv => and_congr_left' (he hv)

theorem limits_iff {maxUnits : ℕ} (h : limits p bits maxUnits = true)
    (v : ℚ) (units : ℕ) :
    check { p with inputMSE := v } bits units = true ↔
      0 ≤ v ∧ v ≤ inputLimit p bits ∧ units ≤ maxUnits :=
  goal_limits_iff (goal := .sign) h v units

def NoiseModel.addressError (m : NoiseModel p u μ) (ω : Ω) : ℝ :=
  m.ks.partialSum (ksTerms p) ω + (switchError (m.iks ω) + modSwitchError (m.addr ω))

def NoiseModel.outputError (m : NoiseModel p u μ) (ω : Ω) : ℝ :=
  m.br.partialSum (brTerms p) ω + rotationError (m.rotation ω)

/-- The total probability of exhausting either decoding margin. -/
theorem safe (ok : check p bits u = true) (m : NoiseModel p u μ) :
    μ.real {ω | 1/8 ≤ |m.addressError ω| ∨ 1/8 ≤ |m.outputError ω|} ≤ 1 / 2^bits := by
  simp only [check, Bool.and_eq_true] at ok
  have ha : μ.real {ω | 1/8 ≤ |m.addressError ω|} ≤
      1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
    unfold NoiseModel.addressError
    refine bothSigns ok.1.2 ?_ m.ks.finish ?_
    · rw [NNReal.coe_add, NNReal.coe_mul, m.input_eq]; simp [addressProxy]
    · intro ω
      unfold addressRadius
      push_cast
      exact (abs_add_le _ _).trans
        (add_le_add (switchError_le (m.iks ω)) (modSwitchError_le (m.addr ω)))
  have hb : μ.real {ω | 1/8 ≤ |m.outputError ω|} ≤
      1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
    unfold NoiseModel.outputError
    refine bothSigns ok.2 ?_ m.br.finish ?_
    · rw [NNReal.coe_add, NNReal.coe_mul]; simp [outputProxy]
    · exact fun ω => rotationError_le (m.rotation ω)
  refine (measureReal_union_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ring)

/-- The two-sided tails share the total probability budget. The message
may vary with the random tape. This is a per-bootstrap guarantee. -/
theorem sound (ok : check p bits u = true) (m : NoiseModel p u μ) (message : Ω → Bool) :
    μ.real {ω | bootstrap (message ω) (m.addressError ω) (m.outputError ω) ≠ message ω}
      ≤ 1 / 2^bits := by
  refine (measureReal_mono ?_).trans (safe ok m)
  intro ω hw
  by_contra h
  simp only [Set.mem_ofPred_eq, not_or, not_le] at h
  exact hw (bootstrap_correct _ h.1 h.2)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
