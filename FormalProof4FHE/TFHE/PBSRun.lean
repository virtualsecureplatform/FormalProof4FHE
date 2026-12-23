module

public import FormalProof4FHE.TFHE.PBSWordSwitch
public import FormalProof4FHE.TFHE.PBSSampling

@[expose] public section

/-!
# A conventional PBS from sampled words

Connect the table laws to the coefficients of the switching and
bootstrapping keys. The local updates determine both noise sums
modulo their respective tori and the final extracted word.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {p : Params} {u : ℕ}

/-- A law for the incoming phase error. Its proxy bounds the error after
quantization. The input can already be on the 32-bit grid. -/
structure InputLaw (p : Params) where
  measure : Measure ℝ
  prob : IsProbabilityMeasure measure
  proxy : ℝ≥0
  value : (proxy : ℝ) = p.inputMSE
  estimate : HasSubgaussianMGF (quantize 32) proxy measure

attribute [instance] InputLaw.prob

def InputLaw.sampled (p : Params) (e : ErrorLaw 32 p.bkSD)
    (h : p.inputMSE = p.bkSD^2) : InputLaw p where
  measure := e.measure
  prob := inferInstance
  proxy := sqProxy p.bkSD
  value := by rw [coe_sqProxy, h]; push_cast; rfl
  estimate := e.estimate

def InputLaw.fresh (p : Params) (h : p.inputMSE = p.bkSD^2) : InputLaw p :=
  .sampled p (.normal _ _) h

def InputLaw.normal (p : Params) (h : 0 ≤ p.inputMSE) : InputLaw p where
  measure := gaussianReal 0 (Real.toNNReal p.inputMSE)
  prob := inferInstance
  proxy := Real.toNNReal p.inputMSE
  value := Real.coe_toNNReal _ (by exact_mod_cast h)
  estimate := quantize_gaussian _ _

/-- High TLWE encryption of the given phase word, with a quantized error. -/
def Encrypted (s : SwitchData p) (m : ℤ) (x : ℝ) : Prop :=
  m + sampleWord 32 x ≡
    s.body - (∑ i, s.prefixKey i * s.prefixMask i) - (∑ i, s.suffixKey i * s.suffix i)
    [ZMOD 2^32]

theorem Encrypted.phase {s : SwitchData p} {m : ℤ} {x : ℝ} (h : Encrypted s m x) :
    SamePhase ((m:ℝ) / 2^32 + quantize 32 x) s.phase := by
  obtain ⟨k, hk⟩ := mod_phase h
  obtain ⟨z, hz⟩ := sampleWord_phase 32 x
  refine ⟨k+z, ?_⟩
  rw [hz, SwitchData.phase]
  push_cast at hk ⊢
  linarith only [hk]

theorem sampled_weight {b : ℕ} {x : ℝ} {y : ℤ} (w : ℤ)
    (h : sampleWord b x ≡ y [ZMOD 2^b]) :
    SamePhase ((w:ℝ) * quantize b x) (((w*y:ℤ):ℝ) / 2^b) := by
  obtain ⟨k, hk⟩ := low_phase h
  obtain ⟨z, hz⟩ := sampleWord_phase b x
  refine ⟨w*(k+z), ?_⟩
  rw [hz, hk]
  push_cast
  ring

abbrev RowIndex (p : Params) := Bool × Fin p.levels × Index

def width (p : Params) := 2 * p.levels * 1024

/-- Enumerate raw coefficients once per CMUX. The order within the
product is arbitrary, but must be the same one used in the table law. -/
def enumerate (p : Params) : RowIndex p ≃ Fin (width p) :=
  Fintype.equivFinOfCardEq (by simp [RowIndex, Index, width, mul_assoc])

def brIndex (i : Fin p.n) (b : Bool) (r : Fin p.levels) (h : Index) : ℕ :=
  i.val * width p + (enumerate p (b,r,h)).val

theorem sum_br (noise : ℕ → ℝ) (i : Fin p.n) :
    (∑ b, ∑ r, ∑ h, (noise (brIndex (p := p) i b r h + 1) - noise (brIndex i b r h))) =
      noise ((i.val+1)*width p) - noise (i.val*width p) := by
  have he := Equiv.sum_comp (enumerate p)
    (fun k => noise (i.val*width p + k.val + 1) - noise (i.val*width p + k.val))
  simp only [Fintype.sum_prod_type] at he
  have ht := telescope (fun n => noise (i.val*width p + n)) (width p)
  simp only [← Nat.add_assoc, Nat.add_zero] at ht
  rw [Nat.succ_mul]
  exact he.trans ht

variable {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {message : Ω → Bool} {center : Ω → ℤ} {lut : LUT}
  {ι : Type*} [MeasurableSpace ι] {count bits : ℕ} {B σ : ℝ} {initial : Ω → ℝ}

def running (t : SampleTable μ ι count bits B σ initial) (k : ℕ) (ω : Ω) : ℝ :=
  rowSum initial t.weight (fun j y => quantize bits (t.table j (t.pick j y) y)) k ω

theorem running_step (t : SampleTable μ ι count bits B σ initial) (k : ℕ) (ω : Ω) :
    running t (k+1) ω - running t k ω =
      t.weight k ω * quantize bits (t.table k (t.pick k ω) ω) := by
  simp [running, rowSum, Finset.sum_range_succ, ← add_assoc]

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

/-- Input error, signed switching tables and TRGSW encryptions of zero.
The table indices and weights are identified with those computed from
the input and intermediate words. No phase-error recurrence is assumed. -/
structure ProgramRun (p : Params) (u : ℕ) (μ : Measure Ω) (center : Ω → ℤ) (lut : LUT) where
  incoming : InputLaw p
  input : Ω → ℝ
  law : HasLaw input incoming.measure μ
  iks : Ω → SwitchData p
  addr : Ω → AddressData p
  low : ∀ ω, LowSteps (iks ω) (addr ω)
  rotation : ∀ ω, RingSteps (addr ω) u lut
  ks : SampleTable μ (Fin (halfStep p.ksBits)) (ksTerms p) p.lowBits 1 p.keySD
    (quantize 32 ∘ input)
  br : SampleTable μ Unit (brTerms p) 32 (maxDigit p) p.bkSD (fun _ => 0)
  encrypted : ∀ ω, Encrypted (iks ω) (center ω) (input ω)
  ks_pick : ∀ ω (i : Fin (switched p)) (r : Fin p.ksRows),
    (ks.pick (i.val*p.ksRows+r.val) ω).val = slot (ksDigit p ((iks ω).suffix i) r)
  ks_sign : ∀ ω (i : Fin (switched p)) (r : Fin p.ksRows),
    ks.weight (i.val*p.ksRows+r.val) ω = -(digitSign (ksDigit p ((iks ω).suffix i) r) : ℝ)
  ks_sample : ∀ ω (i : Fin (switched p)) (r : Fin p.ksRows) (j : Fin (halfStep p.ksBits)),
    sampleWord p.lowBits (ks.table (i.val*p.ksRows+r.val) j ω) ≡
      switchRowError (addr ω).key ((low ω).rows i) ((iks ω).suffixKey i) r j.val [ZMOD 2^p.lowBits]
  br_weight : ∀ ω (i : Fin p.n) b r h,
    br.weight (brIndex (p := p) i b r h) ω =
      (rowWeight (decompose p.bgBits p.levels ((rotation ω).diff i))
        b r ((addr ω).target (i.val+1)) h : ℝ)
  br_sample : ∀ ω (i : Fin p.n) b r h,
    sampleWord 32 (br.table (brIndex (p := p) i b r h) () ω) ≡
      projection (rotation ω).key (extend ((rotation ω).rows i b r)) h.val [ZMOD 2^32]

def ProgramRun.noise (t : ProgramRun p u μ center lut) : NoiseModel p u μ where
  input := t.incoming.proxy
  input_eq := t.incoming.value
  ks := (t.ks.toRows.toWalk (by
    apply HasSubgaussianMGF.of_map t.law.aemeasurable
    rw [t.law.map_eq]
    exact t.incoming.estimate)).changeStep (by rw [one_mul])
  br := t.br.toRows.toWalk HasSubgaussianMGF.fun_zero
  iks := t.iks
  addr := t.addr
  rotation ω := (t.rotation ω).data

def ProgramRun.lowTrace (t : ProgramRun p u μ center lut) (ω : Ω) :
    LowTrace (t.iks ω) (t.addr ω) (fun j => running t.ks j ω) where
  toLowSteps := t.low ω
  noise_step i r := by
    have h := t.ks_sample ω i r (t.ks.pick (i.val*p.ksRows+r.val) ω)
    rw [t.ks_pick] at h
    dsimp only [signedError]
    rw [running_step, t.ks_sign, ← Int.cast_neg]
    exact sampled_weight _ h

def ProgramRun.ringTrace (t : ProgramRun p u μ center lut) (ω : Ω) :
    RingTrace (t.addr ω) u (fun j => running t.br j ω) lut where
  toRingSteps := t.rotation ω
  zero := by simp [running, rowSum]
  noise_step i := by
    intro j n
    rw [show n = width p from rfl,
      ← sum_br (p := p) (fun k => running t.br k ω) i, rowNoise_reindexed]
    simp only [Int.cast_sum, Finset.sum_div]
    apply sum_same
    intro b
    apply sum_same
    intro r
    apply sum_same
    intro h
    rw [running_step, t.br_weight]
    exact sampled_weight _ (t.br_sample ω i b r h)

/-- The sign refresh uses a constant positive polynomial and the two
standard TLWE encodings. -/
abbrev Run (p : Params) (u : ℕ) (μ : Measure Ω) (message : Ω → Bool) :=
  ProgramRun p u μ (fun ω => encodeWord (message ω)) positive

def Run.execution (t : Run p u μ message) (hp : valid p = true) : Execution t.noise message where
  word ω := (t.rotation ω).word
  input ω := by
    change SamePhase (encode (message ω) + running t.ks 0 ω) (t.iks ω).phase
    simpa only [running, rowSum, Finset.range_zero, Finset.sum_empty,
      add_zero, Function.comp_apply, encodeWord_eq] using (t.encrypted ω).phase
  ks ω := (t.lowTrace ω).toSwitch hp
  br ω := (t.ringTrace ω).toRotation

theorem soundRun (ok : check p bits u = true)
    (t : Run p u μ message) :
    μ.real {ω | decodeWord (t.rotation ω).word ≠ message ω} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [check, Bool.and_eq_true] at hp
  exact soundExecution ok (t.execution hp.1.1.1)

theorem soundMeanRun {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (t : Run p u μ message) (l : MeanModel t.noise caps) :
    μ.real {ω | decodeWord (t.rotation ω).word ≠ message ω} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [checkMeans, Bool.and_eq_true] at hp
  exact soundMeanExecution ok l (t.execution hp.1.1.1)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
