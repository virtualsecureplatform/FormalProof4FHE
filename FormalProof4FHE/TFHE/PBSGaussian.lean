module

public import FormalProof4FHE.TFHE.PBSRows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Truncation of ideal normal samples to torus precision

In the real-arithmetic model, truncation toward zero is odd and does not
increase the magnitude. Pairing opposite signs shows that it preserves a
centered normal's sub-Gaussian proxy. This does not model the finite PRNG,
floating-point evaluation or the implementation of std::normal_distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

/-- Unwrapped normalized error before reducing modulo one. -/
def quantize (bits : ℕ) (x : ℝ) : ℝ :=
  let a := (⌊|x| * 2^bits⌋₊ : ℝ) / 2^bits
  if x < 0 then -a else a

theorem quantize_neg (b : ℕ) (x : ℝ) : quantize b (-x) = -quantize b x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [quantize, h, not_lt.mpr (neg_nonneg.mpr h.le)]
  · simp [quantize, h]
  · simp [quantize, h, not_lt.mpr h.le]

theorem quantize_le (b : ℕ) (x : ℝ) : |quantize b x| ≤ |x| := by
  have h : 0 ≤ (⌊|x| * 2^b⌋₊ : ℝ) / 2^b := by positivity
  have h' : (⌊|x| * 2^b⌋₊ : ℝ) / 2^b ≤ |x| :=
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  simp only [quantize]
  split <;> simpa only [abs_neg, abs_of_nonneg h] using h'

/-- Signed truncation toward zero, before reduction to a fixed-width word. -/
def integerPart (x : ℝ) : ℤ :=
  if x < 0 then -(⌊|x|⌋₊ : ℤ) else ⌊|x|⌋₊

private theorem quantize_nonneg_shift (b : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    quantize b (x + k) = quantize b x + k := by
  have h : 0 ≤ x + k := by positivity
  have he : (x+k)*2^b = x*2^b + ((k*2^b:ℕ):ℝ) := by push_cast; ring
  simp only [quantize, not_lt.mpr hx, not_lt.mpr h, ↓reduceIte, abs_of_nonneg hx,
    abs_of_nonneg h, he, Nat.floor_add_natCast (by positivity : 0 ≤ x*2^b)]
  push_cast
  field_simp

theorem quantize_fractional (b : ℕ) (x : ℝ) :
    quantize b x = quantize b (x - integerPart x) + integerPart x := by
  have shift (y : ℝ) (hy : 0 ≤ y) :
      quantize b y = quantize b (y - ⌊y⌋₊) + ⌊y⌋₊ := by
    simpa only [sub_add_cancel] using
      quantize_nonneg_shift b (sub_nonneg.mpr (Nat.floor_le hy)) ⌊y⌋₊
  rcases lt_or_ge x 0 with h | h
  · have he := shift (-x) (neg_nonneg.mpr h.le)
    rw [quantize_neg, neg_sub_left, quantize_neg, add_comm _ x] at he
    simp only [integerPart, h, ↓reduceIte, abs_of_neg h, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
    linarith
  · simpa only [integerPart, not_lt.mpr h, ↓reduceIte, abs_of_nonneg h,
      Int.cast_natCast] using shift x h

/-- Mathematical dtot16 and dtot32. Subtract the integer part, scale by
a power of two, truncate, and wrap. This uses exact arithmetic. -/
def sampleWord (b : ℕ) (x : ℝ) : ℤ :=
  integerPart ((x - integerPart x) * 2^b) % (2:ℤ)^b

/-- Subtracting the integer part first preserves the quantized phase modulo one. -/
theorem sampleWord_phase (b : ℕ) (x : ℝ) :
    ∃ z : ℤ, quantize b x = (sampleWord b x:ℝ) / 2^b + z := by
  have hq (y : ℝ) : quantize b y = (integerPart (y * 2^b):ℝ) / 2^b := by
    have hneg : y * 2^b < 0 ↔ y < 0 := by
      constructor
      · exact fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg h' (by positivity))
      · exact fun h => mul_neg_of_neg_of_pos h (by positivity)
    simp only [quantize, integerPart, hneg,
      abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^b)]
    split <;> push_cast <;> ring
  refine ⟨integerPart x + integerPart ((x-integerPart x)*2^b) / (2:ℤ)^b, ?_⟩
  rw [quantize_fractional b x, hq, sampleWord, Int.emod_def]
  push_cast
  field_simp
  ring

@[fun_prop] theorem quantize_measurable (b : ℕ) : Measurable (quantize b) := by
  have hm : Measurable (fun x : ℝ => |x| * 2^b) := by fun_prop
  have ha : Measurable (fun x : ℝ => (⌊|x| * 2^b⌋₊ : ℝ) / 2^b) :=
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      hm.nat_floor).div_const _
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) ha.neg ha

private theorem paired (b : ℕ) (t x : ℝ) :
    Real.exp (t * quantize b x) + Real.exp (-t * quantize b x) ≤
    Real.exp (t * x) + Real.exp (-t * x) := by
  have h : Real.cosh (t * quantize b x) ≤ Real.cosh (t * x) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (quantize_le b x) (abs_nonneg _)
  rw [Real.cosh_eq, Real.cosh_eq] at h
  rw [neg_mul, neg_mul]
  linarith

private theorem quantize_integrable (b : ℕ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x => Real.exp (t * quantize b x)) (gaussianReal 0 v) := by
  refine ((integrable_exp_mul_gaussianReal t).add
    (integrable_exp_mul_gaussianReal (-t))).mono' ?_ ?_
  · exact (measurable_const.mul (quantize_measurable b)).exp.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans (paired b t x)

theorem quantize_gaussian (b : ℕ) (v : ℝ≥0) :
    HasSubgaussianMGF (quantize b) v (gaussianReal 0 v) where
  integrable_exp_mul := quantize_integrable b v
  mgf_le t := by
    let ν := gaussianReal 0 v
    have symmetry : mgf (quantize b) ν (-t) = mgf (quantize b) ν t := by
      have h : Measure.map (fun x : ℝ => -x) ν = ν := by
        simp [ν, gaussianReal_map_neg]
      have he := integral_map (μ := ν) (φ := fun x : ℝ => -x)
        (f := fun x => Real.exp (t * quantize b x)) measurable_neg.aemeasurable
        (by rw [h]; exact (quantize_integrable b v t).aestronglyMeasurable)
      rw [h] at he
      simpa only [quantize_neg, mul_neg, neg_mul, mgf] using he.symm
    have h : mgf (quantize b) ν t + mgf (quantize b) ν (-t) ≤
        mgf (fun x => x) ν t + mgf (fun x => x) ν (-t) := by
      unfold mgf
      rw [← integral_add (quantize_integrable b v t) (quantize_integrable b v (-t)),
          ← integral_add (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal (-t))]
      exact integral_mono ((quantize_integrable b v t).add (quantize_integrable b v (-t)))
        ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t)))
        (paired b t)
    rw [symmetry] at h
    simp only [ν, mgf_fun_id_gaussianReal, zero_mul, zero_add, neg_sq] at h
    linarith

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℝ} {v : ℝ≥0}

theorem idealInput (b : ℕ) (h : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF (quantize b ∘ X) v μ := by
  apply HasSubgaussianMGF.of_map h.aemeasurable
  rw [h.map_eq]
  exact quantize_gaussian b v

/-- A distributional specification for a single row coefficient.
The centered sub-Gaussian requirement is on the quantized error.
The raw distribution may be continuous or discrete. -/
structure ErrorLaw (bits : ℕ) (σ : ℝ) where
  measure : Measure ℝ
  prob : IsProbabilityMeasure measure
  estimate : HasSubgaussianMGF (quantize bits) (sqProxy σ) measure

attribute [instance] ErrorLaw.prob

def ErrorLaw.normal (bits : ℕ) (σ : ℝ) : ErrorLaw bits σ where
  measure := gaussianReal 0 (sqProxy σ)
  prob := inferInstance
  estimate := quantize_gaussian _ _

variable {bits : ℕ} {σ : ℝ}

theorem ErrorLaw.draw (e : ErrorLaw bits σ) (h : HasLaw X e.measure μ) :
    HasSubgaussianMGF (quantize bits ∘ X) (sqProxy σ) μ := by
  apply HasSubgaussianMGF.of_map h.aemeasurable
  rw [h.map_eq]
  exact e.estimate

theorem ErrorLaw.conditional [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    (e : ErrorLaw bits σ) (hm : m ≤ mΩ) (h : HasLaw X e.measure μ)
    (fresh : ∀ᵐ ω ∂(μ.trim hm), HasLaw X e.measure (condExpKernel μ m ω)) :
    HasCondSubgaussianMGF m hm (quantize bits ∘ X) (sqProxy σ) μ := by
  constructor
  · intro t
    rw [condExpKernel_comp_trim hm]
    exact (e.draw h).integrable_exp_mul t
  · filter_upwards [fresh] with ω hw using (e.draw hw).mgf_le

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

/-- The strategy may be adaptive. Revealing the current sum and the weight
must preserve the law of each selected, unweighted error. -/
structure SampleRows (μ : Measure Ω) [IsProbabilityMeasure μ]
    (count bits : ℕ) (B σ : ℝ) (initial : Ω → ℝ) where
  source : ErrorLaw bits σ
  raw : ℕ → Ω → ℝ
  weight : ℕ → Ω → ℝ
  small : ∀ i < count, ∀ ω, |weight i ω| ≤ B
  law : ∀ i < count, HasLaw (raw i) source.measure μ
  fresh : ∀ i < count, ∃ (s : MeasurableSpace Ω) (hs : s ≤ mΩ),
    Measurable[s] (rowSum initial weight (fun j => quantize bits ∘ raw j) i) ∧
    Measurable[s] (weight i) ∧
    ∀ᵐ ω ∂(μ.trim hs), HasLaw (raw i) source.measure
      (@condExpKernel Ω mΩ _ μ _ s ω)

def SampleRows.toWalk {count bits : ℕ} {B σ : ℝ} {initial : Ω → ℝ}
    (rows : SampleRows μ count bits B σ initial) (h0 : HasSubgaussianMGF initial v μ) :
    Walk μ count v (sqProxy (B * σ)) :=
  Walk.ofRows initial rows.weight (fun i => quantize bits ∘ rows.raw i) h0 rows.small
    (fun i hi => by
      obtain ⟨s, hs, hsum, hw, hf⟩ := rows.fresh i hi
      let _ : MeasurableSpace Ω := mΩ
      exact ⟨s, hs, hsum, hw, rows.source.conditional hs (rows.law i hi) hf⟩)

/-- A fresh input and certified row laws discharge the stochastic obligations
of the worst-case rounding test. The row counts are padded with unused
zero-weight terms as needed. -/
structure FreshModel (p : Params) (u : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] where
  input : Ω → ℝ
  law : HasLaw input (gaussianReal 0 (sqProxy p.bkSD)) μ
  ks : SampleRows μ (ksTerms p) p.lowBits 1 p.keySD (quantize 32 ∘ input)
  br : SampleRows μ (brTerms p) 32 (maxDigit p) p.bkSD (fun _ => 0)
  iks : Ω → SwitchData p
  addr : Ω → AddressData p
  rotation : Ω → RotationData p u

/-- Transport the proxy without changing the partial sum function. -/
def Walk.changeStep {count : ℕ} {start a b : ℝ≥0} (w : Walk μ count start a)
    (h : a = b) : Walk μ count start b where
  partialSum := w.partialSum
  initial := w.initial
  increment := by subst b; exact w.increment

def FreshModel.toNoiseModel {p : Params} {u : ℕ} (m : FreshModel p u μ)
    (h : p.inputMSE = p.bkSD^2) : NoiseModel p u μ where
  input := sqProxy p.bkSD
  input_eq := by rw [coe_sqProxy, h]; push_cast; rfl
  ks := (m.ks.toWalk (idealInput 32 m.law)).changeStep (by rw [one_mul])
  br := m.br.toWalk HasSubgaussianMGF.fun_zero
  iks := m.iks
  addr := m.addr
  rotation := m.rotation

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
