module

public import FormalProof4FHE.TFHE.PBSProbability

@[expose] public section

/-!
# Signed offset decomposition and predictable row selection

The residual calculation is modulo the whole torus. The weight proof
allows the digit multiplying a row error to depend on the preceding
computation. The raw error must still satisfy its conditional MGF bound.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

/-- Offset in units of the last retained digit, as in iksoffsetgen
and offsetgen with one auxiliary limb. -/
def offset (w : ℕ) : ℕ → ℤ
  | 0 => 0
  | l+1 => halfStep w + (2:ℤ)^w * offset w l

/-- Mask one base-2^w field then subtract half the base. -/
def digit (w : ℕ) (x : ℤ) : ℤ := x % (2:ℤ)^w - halfStep w

theorem digit_le (w : ℕ) (x : ℤ) : |(digit w x : ℝ)| ≤ halfStep w := by
  have h := roundingError_le (x - halfStep w) w
  simpa [roundingError, digit] using h

/-- Reconstruct from the low l signed fields. The least significant
digit is visited first, reversing TFHEpp's row array order. -/
def reconstruct (w : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | l+1 => digit w x + (2:ℤ)^w * reconstruct w (x / (2:ℤ)^w) l

private theorem reconstruct_eq (w l : ℕ) (x : ℤ) :
    ∃ k : ℤ, x = reconstruct w x l + offset w l + ((2:ℤ)^w)^l * k := by
  induction l generalizing x with
  | zero => exact ⟨x, by simp [offset, reconstruct]⟩
  | succ l ih =>
    obtain ⟨k,hk⟩ := ih (x / (2:ℤ)^w)
    refine ⟨k, ?_⟩
    rw [reconstruct, offset, digit, pow_succ]
    calc
      x = x % (2:ℤ)^w + (2:ℤ)^w * (x / (2:ℤ)^w) := (Int.emod_add_mul_ediv _ _).symm
      _ = _ := by
        conv_lhs => rw [hk]
        ring

/-- After adding the signed offset, the round-to-nearest bias and
wrapping, discarded bits give exactly roundingError modulo the torus. -/
theorem decomposition (x : ℤ) (w l d : ℕ) :
    let step := (2:ℤ)^d
    let q := step * ((2:ℤ)^w)^l
    let shifted := (x + step * offset w l + halfStep d) % q
    ∃ k : ℤ, x - step * reconstruct w (shifted / step) l = roundingError x d + q * k := by
  intro step q shifted
  have hs : 0 < step := by unfold step; positivity
  let y := x + step * offset w l + halfStep d
  have he : shifted = x + halfStep d +
      step * (offset w l - ((2:ℤ)^w)^l * (y / q)) := by
    change y % q = _
    rw [Int.emod_def]
    unfold y q
    ring
  obtain ⟨z,hz⟩ := reconstruct_eq w l (shifted / step)
  have hd : shifted / step = (x + halfStep d) / step +
      (offset w l - ((2:ℤ)^w)^l * (y / q)) := by
    rw [he, Int.add_mul_ediv_left _ _ hs.ne']
  refine ⟨z + y / q, ?_⟩
  rw [roundingError_eq]
  push_cast
  change x - step * _ = x - ((x + halfStep d) / step) * step + q * _
  have hid : (x + halfStep d) / step = reconstruct w (shifted / step) l +
      ((2:ℤ)^w)^l * (z + y / q) := by
    rw [hz] at hd
    linear_combination -hd
  rw [hid]
  unfold q
  ring

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Once a history reveals a value, it is fixed under the corresponding
conditional law. This applies to both signed weights and table indices. -/
theorem history_fixed {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (hm : m ≤ mΩ) {a : Ω → α} (ha : Measurable[m] a) :
    ∀ᵐ ω ∂(μ.trim hm), ∀ᵐ y ∂(condExpKernel μ m ω), a y = a ω := by
  refine Measure.ae_ae_of_ae_compProd (p := fun z => a z.2 = a z.1) ?_
  rw [compProd_trim_condExpKernel hm]
  have ha' : Measurable a := ha.mono hm le_rfl
  let _ : MeasurableSpace (Ω × Ω) := m.prod mΩ
  apply (ae_map_iff (mβ := m.prod mΩ) ((measurable_id'' hm).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (ha'.comp measurable_snd) (ha.comp measurable_fst))).mpr
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Signed predictable multiplication. No independence of the weights
from each other is needed. -/
theorem weightedRow {a X : Ω → ℝ} {σ B : ℝ} (hm : m ≤ mΩ)
    (ha : Measurable[m] a) (hb : ∀ ω, |a ω| ≤ B)
    (hx : HasCondSubgaussianMGF m hm X (sqProxy σ) μ) :
    HasCondSubgaussianMGF m hm (fun ω => a ω * X ω) (sqProxy (B*σ)) μ := by
  constructor
  · intro t
    rw [condExpKernel_comp_trim hm]
    have hX := Kernel.HasSubgaussianMGF.aestronglyMeasurable hx
    rw [condExpKernel_comp_trim hm] at hX
    have ha' : Measurable a := ha.mono hm le_rfl
    refine ((hx.integrable_exp_mul (B*t)).add (hx.integrable_exp_mul (-B*t))).mono' ?_ ?_
    · exact (aemeasurable_const.mul (ha'.aemeasurable.mul hX.aemeasurable)).exp.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [Pi.add_apply]
      have h := abs_le.mp (hb ω)
      rcases le_total 0 (t * X ω) with hpos | hneg
      · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h.2 hpos])
      · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonpos_right h.1 hneg])
  · filter_upwards [history_fixed (μ := μ) hm ha, hx.mgf_le] with ω hw hmgf
    intro t
    have he : (fun y => a y * X y) =ᵐ[condExpKernel μ m ω] fun y => a ω * X y :=
      hw.mono fun y hy => by simp only [hy]
    rw [mgf_congr he, mgf_const_mul]
    refine (hmgf (a ω * t)).trans (Real.exp_le_exp.mpr ?_)
    rw [coe_sqProxy, coe_sqProxy, mul_pow, mul_pow]
    have hsq := sq_le_sq.mpr ((hb ω).trans (le_abs_self B))
    nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ σ^2 * t^2)]

/-- Sum the selected raw row errors, with the sign of a possible negacyclic
wrap already included in the weight. -/
def rowSum (initial : Ω → ℝ) (weight noise : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  initial ω + ∑ j ∈ Finset.range i, weight j ω * noise j ω

/-- Build a Walk from unweighted row errors. The history is required to
determine both the current sum and the chosen coefficient. For the table
lookups B is 1. For the external product use B = maxDigit p. -/
def Walk.ofRows {count : ℕ} {start : ℝ≥0} {B σ : ℝ} (initial : Ω → ℝ)
    (weight noise : ℕ → Ω → ℝ)
    (h0 : HasSubgaussianMGF initial start μ)
    (hb : ∀ i < count, ∀ ω, |weight i ω| ≤ B)
    (fresh : ∀ i < count, ∃ (s : MeasurableSpace Ω) (hs : s ≤ mΩ),
      Measurable[s] (rowSum initial weight noise i) ∧ Measurable[s] (weight i) ∧
      HasCondSubgaussianMGF s hs (noise i) (sqProxy σ) μ) :
    Walk μ count start (sqProxy (B * σ)) where
  partialSum := rowSum initial weight noise
  initial := by
    have he : rowSum initial weight noise 0 = initial := by funext; simp [rowSum]
    rw [he]
    exact h0
  increment i hi := by
    obtain ⟨s,hs,hsum,hw,hnoise⟩ := fresh i hi
    let _ : MeasurableSpace Ω := mΩ
    have he : rowSum initial weight noise (i+1) - rowSum initial weight noise i =
        fun ω => weight i ω * noise i ω := by
      funext
      simp [rowSum, Finset.sum_range_succ, ← add_assoc]
    refine ⟨s,hs,hsum,?_⟩
    rw [he]
    exact weightedRow hs hw (hb i hi) hnoise

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
