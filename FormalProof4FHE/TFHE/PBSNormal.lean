module

public import FormalProof4FHE.TFHE.PBSNormalCheck
public import FormalProof4FHE.TFHE.PBSLookup
public import FormalProof4FHE.TFHE.PBSMoments
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Certified Gaussian tails for the reference variance model. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Normal

noncomputable section

/-- Integrate the exponential of the tangent to the log density at r. -/
theorem mills {v : ℝ≥0} (hv : 0 < (v:ℝ)) {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 v).real (Set.Ici r) ≤
      (Real.sqrt (2 * Real.pi * v))⁻¹ * (v/r) * Real.exp (-(r^2)/(2*v)) := by
  let a := -r / (v:ℝ)
  let c := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (r^2/(2*v))
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hv
  have hv' : v ≠ 0 := by exact_mod_cast hv.ne'
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv',
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici
      (fun x _ => gaussianPDFReal_nonneg _ _ _)), integral_Ici_eq_integral_Ioi]
  refine le_trans (setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
    ((integrableOn_exp_mul_Ioi ha r).const_mul c) measurableSet_Ioi ?_) ?_
  · intro x _
    simp only [gaussianPDFReal, sub_zero, c, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    unfold a
    field_simp
    nlinarith [sq_nonneg (x-r)]
  · rw [integral_const_mul, integral_exp_mul_Ioi ha r]
    have he : -(r^2)/(2*(v:ℝ)) = r^2/(2*v) + a*r := by unfold a; ring
    rw [he, Real.exp_add]
    unfold a c
    exact le_of_eq (by field_simp)

theorem exp_lower (x : ℚ) (hr : 0 ≤ remainder x) :
    (expLower x : ℝ) ≤ Real.exp x := by
  have hl : Real.log 2 ≤ (Tail.logTwoUpper:ℝ) := by
    refine Real.log_two_lt_d9.le.trans ?_
    norm_num [Tail.logTwoUpper]
  have hu : (remainder x : ℝ) ≤ (x:ℝ) - exponent x * (Tail.logTwoUpper:ℝ) := by
    exact_mod_cast (show remainder x ≤ x - exponent x * Tail.logTwoUpper from min_le_right _ _)
  have hn : 0 ≤ (remainder x : ℝ) := by exact_mod_cast hr
  let u : ℝ := (remainder x:ℝ) / 32
  have he : (1+u)^32 ≤ Real.exp (remainder x) := by
    have he' := pow_le_pow_left₀ (show 0 ≤ 1+u by unfold u; positivity)
      (show 1+u ≤ Real.exp u by rw [add_comm]; exact Real.add_one_le_exp _) 32
    rw [← Real.exp_nat_mul, show ((32:ℕ):ℝ)*u = remainder x by unfold u; push_cast; ring] at he'
    exact he'
  unfold expLower
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  rw [show (2:ℝ)^exponent x = Real.exp (exponent x * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)], ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (exponent x))])
private theorem double_mills {v r q : ℝ} (hv : 0 < v) (hr : 0 < r) (hq : 0 ≤ q)
    (h : 2 ≤ q^2 * Real.pi * (r^2/v) * Real.exp (r^2/v)) :
    let m := (Real.sqrt (2 * Real.pi * v))⁻¹ * (v/r) * Real.exp (-(r^2)/(2*v))
    m + m ≤ q := by
  intro m
  have he : (m+m)^2 * Real.pi * (r^2/v) * Real.exp (r^2/v) = 2 := by
    unfold m
    rw [← two_mul, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)* (-(r^2)/(2*v)) = -(r^2/v) by push_cast; ring,
      Real.exp_neg]
    field_simp
  rw [← he] at h
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (le_of_mul_le_mul_right
    (le_of_mul_le_mul_right h (by positivity)) (by positivity)) Real.pi_pos) hq

theorem gaussian_tail {s : Stage} {q : ℚ} (ok : fits s q = true)
    {v : ℝ≥0} (hv : (v:ℝ) = s.variance) :
    (gaussianReal 0 v).real {x | (s.margin:ℝ) ≤ |x|} ≤ (q:ℝ) := by
  unfold fits at ok
  obtain ⟨hr,hvpos,hrem,hq,hcomp⟩ := of_decide_eq_true ok
  have hp : 0 < (v:ℝ) := by rw [hv]; exact_mod_cast hvpos
  have hr' : 0 < (s.margin:ℝ) := by exact_mod_cast hr
  let t := Set.Ici (s.margin:ℝ)
  have hs : (gaussianReal 0 v).real ((fun x : ℝ => -x) ⁻¹' t) =
      (gaussianReal 0 v).real t := by
    rw [measureReal_def, measureReal_def]
    rw [← Measure.map_apply (by fun_prop) (show MeasurableSet t from measurableSet_Ici),
      gaussianReal_map_neg, neg_zero]
  refine le_trans (measureReal_mono (s₂ := t ∪ ((fun x : ℝ => -x) ⁻¹' t)) ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ?_)
  · intro x hx
    exact le_abs.mp hx
  rw [hs]
  refine (add_le_add (mills hp hr') (mills hp hr')).trans
    (double_mills hp hr' (by exact_mod_cast hq) ?_)
  have hpi : (piLower:ℝ) ≤ Real.pi := by
    refine le_trans ?_ Real.pi_gt_d6.le
    norm_num [piLower]
  have hc := (Rat.cast_le (K:=ℝ)).mpr hcomp
  have hx := exp_lower _ hrem
  push_cast at hc hx
  rw [hv]
  refine hc.trans ?_
  have hn : 0 ≤ (piLower:ℝ) := by norm_num [piLower]
  have hv' : 0 < (s.variance:ℝ) := by exact_mod_cast hvpos
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  gcongr
open Reference Tail Tail.Words

theorem before_variance (p : Params) (o : Options) :
    (before p o).variance = p.inputMSE + ((switching p).variance +
      (if 32 - p.lowBits = 0 then 0 else (copied p:ℚ)/(16*2^64))) +
      (addressTerms p.n ⟨0,1/(12*2048^2)⟩).variance := by
  rw [address_continuous, ← switching_variance]
  rfl

theorem after_variance (p : Params) (o : Options) (hg : 0 < p.bgBits)
    (hl : p.levels*p.bgBits < 32) :
    (after p o).variance = ((cmuxStep p).repeatSum p.n).variance + o.fftVariance := by
  simp only [after, Moment.repeatSum, cmux_variance p hg hl]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : Params} {o : Options} {bits : ℕ} {b : Bounds}

/-- The only distributional contract needed at a stage. Discrete errors
can satisfy this inequality without having a continuous law. -/
def Envelope (μ : Measure Ω) (X : Ω → ℝ) (s : Stage) : Prop :=
  ∃ v : ℝ≥0, (v:ℝ) = s.variance ∧ μ.real {ω | 1/8 ≤ |X ω|} ≤
    (gaussianReal 0 v).real {z | (s.margin:ℝ) ≤ |z|}

theorem Envelope.of_normal {X Y : Ω → ℝ} {s : Stage} {v : ℝ≥0}
    (hv : (v:ℝ) = s.variance) (hy : HasLaw Y (gaussianReal 0 v) μ)
    (bias : ∀ ω, |X ω| ≤ |Y ω| + (1/8 - (s.margin:ℝ))) : Envelope μ X s := by
  refine ⟨v,hv,?_⟩
  rw [measureReal_def, measureReal_def, ← hy.map_eq,
    Measure.map_apply_of_aemeasurable hy.aemeasurable (show MeasurableSet {z : ℝ | (s.margin:ℝ) ≤ |z|} from isClosed_le continuous_const continuous_abs |>.measurableSet)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω h
  change 1/8 ≤ |X ω| at h
  change (s.margin:ℝ) ≤ |Y ω|
  linarith [bias ω]

structure Run (Ω : Type*) (lut : LUT) (center : ℤ) where
  addr : Ω → ℝ
  output : Ω → ℝ
  index : Ω → ℤ
  word : Ω → Fin (2^32)
  address_eq : ∀ ω, SamePhase ((center:ℝ)/2^32 + addr ω) ((index ω:ℝ)/2048)
  output_eq : ∀ ω, SamePhase (encode (readBit lut (index ω)) + output ω)
    (((word ω).val:ℝ)/2^32)

variable {lut : LUT} {center : ℤ} {bit : Bool}

/-- Reuse the phase identities of the existing word-level execution.
The Gaussian envelopes remain separate hypotheses. -/
def Run.ofLookup [StandardBorelSpace Ω] {u : ℕ} {model : NoiseModel p u μ}
    (t : Lookup model (fun _ => center) lut) (hp : valid p = true) : Run Ω lut center where
  addr := model.addressError
  output := model.outputError
  index ω := (model.addr ω).index
  word := t.word
  address_eq := t.index hp
  output_eq ω := (t.br ω).finish (valid_precisions hp).2

theorem single (ok : check p o bits b = true) (t : Run Ω lut center)
    (hw : Window lut center bit) (ha : Envelope μ t.addr (before p o))
    (ho : Envelope μ t.output (after p o)) :
    μ.real {ω | decodeWord (t.word ω) ≠ bit} ≤ (b.addr:ℝ) + b.output := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨_,hva,ha⟩ := ha
  obtain ⟨_,hvo,ho⟩ := ho
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (ha.trans (gaussian_tail ok.1.2 hva)) (ho.trans (gaussian_tail ok.2 hvo))))
  intro ω h
  change 1/8 ≤ |t.addr ω| ∨ 1/8 ≤ |t.output ω|
  by_contra! bad
  apply h
  obtain ⟨k,hk⟩ := t.output_eq ω
  rw [hw.select (t.address_eq ω) bad.1] at hk
  rw [← decodeWord_matches, ← signedPhase_add_int _ k, ← hk, unwrapped bit _ bad.2]
  have hh := abs_lt.mp bad.2
  cases bit <;> simp [encode] <;> linarith

theorem batch (ok : check p o bits b = true)
    (bad : Fin o.calls → Ω → Prop)
    (h : ∀ i, μ.real {ω | bad i ω} ≤ (b.addr:ℝ) + b.output) :
    μ.real {ω | ∃ i, bad i ω} ≤ 1 / 2^bits := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  let s (i : Fin o.calls) := {ω | bad i ω}
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le Finset.univ s).trans
      ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  · rintro ω ⟨i,hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc := (Rat.cast_le (K:=ℝ)).mpr ok.1.1.2.2.2.2
    push_cast at hc
    exact hc

/-- The calls can have different tables and inputs, and can share randomness.
Each marginal tail hypothesis must hold on this same probability space. -/
theorem batch_sound (ok : check p o bits b = true)
    {tables : Fin o.calls → LUT} {centers : Fin o.calls → ℤ} {expected : Fin o.calls → Bool}
    (t : ∀ i, Run Ω (tables i) (centers i))
    (hw : ∀ i, Window (tables i) (centers i) (expected i))
    (ha : ∀ i, Envelope μ (t i).addr (before p o))
    (ho : ∀ i, Envelope μ (t i).output (after p o)) :
    μ.real {ω | ∃ i, decodeWord ((t i).word ω) ≠ expected i} ≤ 1 / 2^bits :=
  batch ok (fun i ω => decodeWord ((t i).word ω) ≠ expected i)
    (fun i => single ok (t i) (hw i) (ha i) (ho i))

theorem sound (ok : check p o bits b = true) (t : Run Ω lut center)
    (hw : Window lut center bit) (ha : Envelope μ t.addr (before p o))
    (ho : Envelope μ t.output (after p o)) :
    μ.real {ω | decodeWord (t.word ω) ≠ bit} ≤ 1 / 2^bits := by
  have hn : 0 < o.calls := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.2.2.1
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (batch ok (fun _ ω => decodeWord (t.word ω) ≠ bit) (fun _ => single ok t hw ha ho))
  exact fun _ h => ⟨⟨0,hn⟩, h⟩

end
end FormalProof4FHE.TFHE.PBSCheck.Normal
