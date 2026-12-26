module

public import FormalProof4FHE.TFHE.PBSFFTBackend

@[expose] public section

/-!
# The level-1 two-input gates

The gate combines two fresh, independently quantized input errors with
signed integer weights before switching. Its input law is the pushforward
of the two independent draws. This is a single gate, with fresh evaluation-key
errors independent of those draws.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Gate

noncomputable section

theorem window (g : Gate) (a b : Bool) : Window positive (g.center a b) (g.truth a b) := by
  intro j h
  rw [abs_lt] at h
  rw [readBit_eq]
  cases g <;> cases a <;> cases b <;>
    simp [center, form, truth, encodeWord, positive] at * <;> omega

/-- Quantization fixes every point on the signed high-word grid. -/
theorem quantize_grid (n : ℤ) : quantize 32 ((n:ℝ)/2^32) = (n:ℝ)/2^32 := by
  have hn : |(n:ℝ)| = (n.natAbs:ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs : (n:ℝ)/2^32 < 0 ↔ (n:ℝ) < 0 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^32), zero_mul]
  simp only [quantize, hs, abs_div, abs_of_pos (show (0:ℝ) < 2^32 by positivity),
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^32 ≠ 0), hn, Nat.floor_natCast]
  rw [← hn]
  split
  · next h => rw [abs_of_neg h, neg_div, neg_neg]
  · next h => rw [abs_of_nonneg (not_lt.mp h)]

variable (g : Gate) (p : Params)

/-- Two independent draws, before truncation. -/
def pairLaw (p : Params) (e : ErrorLaw 32 p.bkSD := .normal _ _) :=
  e.measure.prod e.measure

instance pairLaw_prob (p : Params) (e : ErrorLaw 32 p.bkSD) :
    IsProbabilityMeasure (pairLaw p e) := by
  unfold pairLaw
  infer_instance

def combine (z : ℝ × ℝ) : ℝ :=
  g.form.left * quantize 32 z.1 + g.form.right * quantize 32 z.2

theorem measurable_combine : Measurable g.combine := by unfold combine; fun_prop

theorem combine_grid (z : ℝ × ℝ) :
    ∃ k : ℤ, g.combine z =
      ((g.form.left * sampleWord 32 z.1 + g.form.right * sampleWord 32 z.2 + 2^32*k:ℤ):ℝ)/2^32 := by
  obtain ⟨i,hi⟩ := sampleWord_phase 32 z.1
  obtain ⟨j,hj⟩ := sampleWord_phase 32 z.2
  refine ⟨g.form.left*i + g.form.right*j, ?_⟩
  rw [combine, hi, hj]
  push_cast
  ring

theorem quantize_combine (z : ℝ × ℝ) : quantize 32 (g.combine z) = g.combine z := by
  obtain ⟨k,hk⟩ := g.combine_grid z
  rw [hk, quantize_grid]

theorem combined_word (z : ℝ × ℝ) : sampleWord 32 (g.combine z) ≡
    g.form.left * sampleWord 32 z.1 + g.form.right * sampleWord 32 z.2 [ZMOD 2^32] := by
  obtain ⟨k,hk⟩ := g.combine_grid z
  obtain ⟨i,hi⟩ := sampleWord_phase 32 (g.combine z)
  rw [g.quantize_combine] at hi
  conv_lhs at hi => rw [hk]
  rw [Int.modEq_iff_dvd]
  refine ⟨i-k, ?_⟩
  push_cast at hi
  apply Int.cast_injective (α := ℝ)
  push_cast
  linarith only [hi]

def distribution (e : ErrorLaw 32 p.bkSD := .normal _ _) : Measure ℝ :=
  (pairLaw p e).map g.combine

instance distribution_prob (e : ErrorLaw 32 p.bkSD) :
    IsProbabilityMeasure (g.distribution p e) := by
  constructor
  rw [distribution, Measure.map_apply g.measurable_combine MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

def variance : ℝ≥0 :=
  sqProxy g.form.left * sqProxy p.bkSD + sqProxy g.form.right * sqProxy p.bkSD

theorem proxy_eq : (g.variance p : ℝ) = (g.proxy p : ℝ) := by
  simp only [variance, NNReal.coe_add, NNReal.coe_mul, coe_sqProxy, proxy]
  push_cast
  ring

theorem combination (e : ErrorLaw 32 p.bkSD := .normal _ _) :
    HasSubgaussianMGF g.combine (g.variance p) (pairLaw p e) := by
  let μ := e.measure
  have h : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod μ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
    exact Measure.map_id
  have hx : HasLaw Prod.fst μ (μ.prod μ) := measurePreserving_fst.hasLaw
  have hy : HasLaw Prod.snd μ (μ.prod μ) := measurePreserving_snd.hasLaw
  exact ((e.draw hx).const_mul g.form.left).add_of_indepFun
    ((e.draw hy).const_mul g.form.right)
    (h.comp (measurable_const.mul (quantize_measurable 32))
      (measurable_const.mul (quantize_measurable 32)))

def inputLaw (h : p.inputMSE = g.proxy p) (e : ErrorLaw 32 p.bkSD := .normal _ _) :
    InputLaw p where
  measure := g.distribution p e
  prob := inferInstance
  proxy := g.variance p
  value := by rw [h, g.proxy_eq]
  estimate := by
    apply (g.combination p e).congr_identDistrib
    refine ⟨g.measurable_combine.aemeasurable, (quantize_measurable 32).aemeasurable, ?_⟩
    rw [distribution, Measure.map_map (quantize_measurable _) g.measurable_combine]
    exact congrArg (fun f => (pairLaw p e).map f) (funext fun x => (g.quantize_combine x).symm)

variable {p : Params} {bits u k c : ℕ} {ε : ℝ}

structure Mask (p : Params) where
  front : Fin (copied p) → ℤ
  rest : Fin (switched p) → ℤ

def withMask (s : Setup p) (x : Mask p) : Setup p :=
  { s with prefixMask := x.front, suffixMask := x.rest }

def component (x y : ℤ) : ℤ := (g.form.left*x + g.form.right*y) % 2^32

def merge (x y : Mask p) : Mask p :=
  ⟨fun i => g.component (x.front i) (y.front i), fun i => g.component (x.rest i) (y.rest i)⟩

private theorem dot_merge {ι : Type*} [Fintype ι] (key x y : ι → ℤ) :
    ∑ i, key i * g.component (x i) (y i) ≡
      g.form.left * (∑ i, key i * x i) + g.form.right * (∑ i, key i * y i) [ZMOD 2^32] := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_modEq
  intro i
  have h : g.component (x i) (y i) ≡ g.form.left*x i + g.form.right*y i [ZMOD 2^32] :=
    Int.emod_emod _ _
  exact (h.mul_left (key i)).trans (by ring_nf; exact Int.ModEq.refl _)

def bodyWord (s : Setup p) (m : Mask p) (a : Bool) (e : ℤ) :=
  ((withMask s m).input (encodeWord a) (fun _ => e)).body

def body (s : Setup p) (m : Mask p) (a : Bool) (z : ℝ) :=
  bodyWord s m a (sampleWord 32 z)

/-- Combining two encrypted words commutes with forming the signed
input error. This is deterministic, including wraparound and the offset. -/
theorem combined_body_word (s : Setup p) (x y : Mask p) (a b : Bool) (l r : ℤ)
    (t : Errors p) (ht : t none ≡ g.form.left*l + g.form.right*r [ZMOD 2^32]) :
    ((withMask s (g.merge x y)).input (g.center a b) t).body =
      (g.form.left * bodyWord s x a l + g.form.right * bodyWord s y b r +
        g.form.offset * 2^29) % 2^32 := by
  let plain (m : Mask p) (v : Bool) (e : ℤ) := encodeWord v + e +
    (∑ i, s.suffixKey i * m.rest i) + (∑ i, s.prefixKey i * m.front i)
  have hx : bodyWord s x a l ≡ plain x a l [ZMOD 2^32] := Int.emod_emod _ _
  have hy : bodyWord s y b r ≡ plain y b r [ZMOD 2^32] := Int.emod_emod _ _
  have h := ((hx.mul_left g.form.left).add (hy.mul_left g.form.right)).add_right
    (g.form.offset * 2^29)
  have he := ((ht.add_left (g.center a b)).add
    (g.dot_merge s.suffixKey x.rest y.rest)).add (g.dot_merge s.prefixKey x.front y.front)
  rw [Setup.input]
  refine he.trans (Int.ModEq.trans ?_ h.symm)
  unfold plain center
  ring_nf
  exact Int.ModEq.refl _

/-- The componentwise signed sum of two encrypted TLWEs, including the
body-only offset, equals the input used in the proof. The two original
masks and the two primitive draws are arbitrary here. -/
theorem combined_body (s : Setup p) (x y : Mask p) (a b : Bool) (z : ℝ × ℝ)
    (t : Tape p) (ht : t none = g.combine z) :
    ((withMask s (g.merge x y)).input (g.center a b) (words t)).body =
      (g.form.left * body s x a z.1 + g.form.right * body s y b z.2 +
        g.form.offset * 2^29) % 2^32 := by
  apply g.combined_body_word s x y a b (sampleWord 32 z.1) (sampleWord 32 z.2)
  rw [show words t none = sampleWord 32 (g.combine z) from congrArg (sampleWord 32) ht]
  exact g.combined_word z

/-- All secrets and masks are fixed, including the combined mask. The
only randomness is the fresh pair and the independent key table errors. -/
theorem bound (ok : check p bits u = true) (hv : p.inputMSE = g.proxy p)
    (s : Setup p) (f : Backend p) (hu : Bounded s f u) (a b : Bool) :
    (lawWith p (g.distribution p)).real
      {x | s.evaluate f (g.center a b) (words x) positive ≠ g.truth a b} ≤ 1 / 2^bits :=
  inputLookup ok (g.inputLaw p hv) s f hu (g.window a b)

theorem fftBound {conv : Conversion} (ok : check p bits u = true) (hv : p.inputMSE = g.proxy p)
    (s : Setup p) (lib : Fourier.Library p) (h : Fourier.Accurate lib ε conv)
    (hc : Fourier.Caps p ε k c conv) (hu : componentBudget p k c ≤ u) (a b : Bool) :
    (lawWith p (g.distribution p)).real
      {x | lib.execute s (g.center a b) (words x) positive ≠ g.truth a b} ≤ 1 / 2^bits :=
  lib.withInput s ok (g.inputLaw p hv) h hc hu (g.window a b)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Gate
