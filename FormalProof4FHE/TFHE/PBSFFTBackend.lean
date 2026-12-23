module

public import FormalProof4FHE.TFHE.PBSFFT

@[expose] public section

/-!
# Applying a transform accuracy contract to TFHEpp's rank-one path

The numerical library has two calls, the single polynomial multiplication
in key generation and the fused sum of 2*l convolutions in blind rotation.
Its inputs use signed lifts of 32-bit words. Its returned integers stand
for the conversion results just before reducing to the low 32 bits.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

noncomputable section

variable {p : Params} {ε : ℝ} {k c u bits : ℕ} {conv : Conversion}

def signed (a : ℤ) := (a + 2^31) % 2^32 - 2^31

theorem signed_mod (a : ℤ) : signed a ≡ a [ZMOD 2^32] := by
  unfold Int.ModEq signed
  omega

theorem signed_small (a : ℤ) : |(signed a : ℝ)| ≤ 2^31 := by
  have h : |signed a| ≤ 2^31 := by rw [abs_le]; unfold signed; omega
  exact_mod_cast h

theorem signed_eq {a b : ℤ} (h : a ≡ b [ZMOD 2^32]) : signed a = signed b := by
  exact congrArg (fun i : ℤ => i - 2^31) (h.add_right (2^31))

theorem centered_product (key mask : Poly) (j : Index) :
    convolution key (signed ∘ mask) j ≡ convolution key mask j [ZMOD 2^32] := by
  apply sum_modEq
  intro i
  unfold value
  exact ((signed_mod _).mul_left _).mul_left _

abbrev Row (p : Params) := Bool × Fin p.levels

def digits (a : AddressData p) (i : Fin p.n) (old : Stored) (z : Row p) : Poly :=
  decompose p.bgBits p.levels (difference a i old) z.1 z.2

theorem digits_small (a : AddressData p) (i : Fin p.n) (old : Stored) (z : Row p) (h : Index) :
    |(digits a i old z h : ℝ)| ≤ maxDigit p :=
  signedDigit_le _ _ _ _

def column (sel : ℤ) (rows : KeyBlock p) (b : Bool) (z : Row p) : Poly :=
  fun j => signed (rows z.1 z.2 b j +
    if z.1 = b ∧ j = 0 then sel * gadget p.bgBits p.levels z.2 else 0)

theorem column_mod (sel : ℤ) (rows : KeyBlock p) (b : Bool) (z : Row p) (j : ℤ) :
    value (column sel rows b z) j ≡
      extend (rows z.1 z.2) b j + diagonal p.bgBits p.levels sel z.1 z.2 b j [ZMOD 2^32] := by
  unfold value column
  refine ((signed_mod _).mul_left (sign j)).trans ?_
  unfold Int.ModEq
  apply congrArg (fun v : ℤ => v % (2^32))
  by_cases hb : z.1 = b <;> by_cases hj : position j = 0 <;>
    simp [hb, hj, extend, diagonal, delta]
  ring

theorem column_product (a : AddressData p) (i : Fin p.n) (old : Stored)
    (rows : KeyBlock p) (b : Bool) (j : Index) :
    (∑ z : Row p, convolution (digits a i old z) (column (selector (a.key i)) rows b z) j) ≡
      product (decompose p.bgBits p.levels (difference a i old))
        ((fun t r => extend (rows t r)) + diagonal p.bgBits p.levels (selector (a.key i)))
        b j.val [ZMOD 2^32] := by
  rw [Fintype.sum_prod_type]
  apply sum_modEq
  intro t
  apply sum_modEq
  intro r
  apply sum_modEq
  intro h
  exact (column_mod (selector (a.key i)) rows b (t,r) _).mul_left _

/-- A single multiplication and a fused multiply-accumulate. Inputs to
the former are the small key and signed mask. -/
structure Library (p : Params) where
  mul : Poly → Poly → Poly
  fused : (Row p → Poly) → (Row p → Poly) → Poly

/-- Sufficient deterministic accuracy conditions. Each reference
coefficient is obtained from the actual signed inputs to the call. -/
structure Accurate (lib : Library p) (ε : ℝ) (conv : Conversion := .unit) : Prop where
  nonneg : 0 ≤ ε
  single : ∀ key mask : Poly, (∀ j, |(key j:ℝ)| ≤ 1) → (∀ j, |(mask j:ℝ)| ≤ 2^31) →
    ∀ j, Nonempty (Approx (fun _ : Unit => key) (fun _ => mask) 1 (2^31) ε j (lib.mul key mask j) conv)
  batch : ∀ d rows : Row p → Poly, (∀ z j, |(d z j:ℝ)| ≤ maxDigit p) →
    (∀ z j, |(rows z j:ℝ)| ≤ 2^31) → ∀ j,
    Nonempty (Approx d rows (maxDigit p) (2^31) ε j (lib.fused d rows j) conv)

structure Caps (p : Params) (ε : ℝ) (k c : ℕ) (conv : Conversion := .unit) : Prop where
  single : allowance 1 1 (2^31) ε conv < k+1
  batch : allowance (2*p.levels) (maxDigit p) (2^31) ε conv < c+1

theorem caps_of_check {precision : ℕ} (h : transformCaps p precision k c conv = true) :
    Caps p (1/2^precision) k c conv := by
  simp only [transformCaps, decide_eq_true_eq] at h
  constructor
  · have ht := (Rat.cast_lt (K := ℝ)).mpr h.2.1
    unfold transformBound at ht
    push_cast at ht
    simpa only [allowance, Nat.cast_one] using ht
  · have ht := (Rat.cast_lt (K := ℝ)).mpr h.2.2.2
    unfold transformBound at ht
    push_cast at ht
    unfold allowance
    push_cast
    exact ht

namespace Library

variable (lib : Library p) (s : Setup p)

def gen (rows : KeyBlock p) : BodyError p :=
  fun t r j =>
    let mask := signed ∘ rows t r false
    lib.mul s.highKey mask j - convolution s.highKey mask j

def error : Backend p := fun i a old rows =>
  if skip a i then 0 else fun b j =>
  let d := digits a i old
  let y := column (selector (a.key i)) rows b
  lib.fused d y j - ∑ z, convolution (d z) (y z) j

def numerical (h : Accurate lib ε conv) (hc : Caps p ε k c conv) : Numerical p k c where
  gen _ := lib.gen s
  cmux := lib.error
  key_bound _ rows t r j := by
    let mask := signed ∘ rows t r false
    obtain ⟨q⟩ := h.single s.highKey mask
      (fun j => by exact_mod_cast s.highSmall j) (fun _ => signed_small _) j
    have he := q.integer_error h.nonneg (cap := k) (by simpa using hc.single)
    rw [Fintype.sum_unique] at he
    exact_mod_cast he
  cmux_bound i a old rows b j := by
    by_cases hs : skip a i = true
    · simp [error, hs]
    rw [error, ite_eq_right hs]
    obtain ⟨q⟩ := h.batch (digits a i old) (column (selector (a.key i)) rows b)
      (digits_small a i old) (fun _ _ => signed_small _) j
    have he := q.integer_error h.nonneg (cap := c) (by simpa [Row] using hc.batch)
    exact_mod_cast he

/-- The TRLWE body uses the library multiplication, followed by addition
of the error word and reduction modulo 2^32. -/
def makeKey (x : Errors p) (i : Fin p.n) : KeyBlock p := fun t r b j =>
  let mask := s.ringMask i t r
  if b then (x (some (.inr (brNumber (p := p) i t r j))) +
    lib.mul s.highKey (signed ∘ mask) j) % 2^32 else mask j

theorem generated (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (x : Errors p) (i : Fin p.n)
    (t : Bool) (r : Fin p.levels) (b : Bool) (j : Index) :
    (lib.numerical s h hc).generated i (s.block x i) t r b j ≡
      lib.makeKey s x i t r b j [ZMOD 2^32] := by
  cases b
  · change s.ringMask i t r j + 0 ≡ s.ringMask i t r j [ZMOD 2^32]
    rw [add_zero]
  let mask := s.ringMask i t r
  let z := x (some (.inr (brNumber (p := p) i t r j)))
  let v := lib.mul s.highKey (signed ∘ mask) j
  change (z + convolution s.highKey mask j) % 2^32 +
    (v - convolution s.highKey (signed ∘ mask) j) ≡ (z+v) % 2^32 [ZMOD 2^32]
  have hm : (z + convolution s.highKey mask j) % 2^32 ≡
      z + convolution s.highKey (signed ∘ mask) j [ZMOD 2^32] := by
    refine Int.ModEq.trans ?_ ((centered_product s.highKey mask j).symm.add_left z)
    exact Int.emod_emod _ _
  refine (hm.add_right _).trans ?_
  rw [add_assoc, add_sub_cancel]
  exact (Int.emod_emod _ _).symm

def step (a : AddressData p) (i : Fin p.n) (old : Stored) (rows : KeyBlock p) : Stored :=
  if skip a i then (fun b j => old b j % 2^32) else
  fun b j => (old b j +
    lib.fused (digits a i old) (column (selector (a.key i)) rows b) j) % 2^32

theorem step_eq (hp : p.levels*p.bgBits ≤ 32) (a : AddressData p) (i : Fin p.n)
    (old : Stored) (rows : KeyBlock p) :
    cmuxStep lib.error a i old rows = lib.step a i old rows := by
  by_cases hs : skip a i = true
  · rw [step, ite_eq_left hs]
    exact cmuxStep_skip hp _ _ _ _ _ hs (by simp [error, hs])
  funext b j
  simp only [cmuxStep, store, update, Pi.add_apply, extend_at, step, ite_eq_right hs]
  have hp := (column_product a i old rows b j).symm
  refine Int.ModEq.trans ((hp.add_left (old b j)).add_right _) ?_
  rw [error, ite_eq_right hs, add_assoc, add_sub_cancel]

/-- A program using only the library calls on signed input words.
The mask and error of every TRLWE row are explicit. -/
def accumulator (center : ℤ) (x : Errors p) (lut : LUT) : Stored :=
  let a := s.address center x
  states (firstAcc lut a)
    (fun i old => lib.step a i old (lib.makeKey s x i)) p.n

theorem accumulator_eq (hp : valid p = true) (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (center : ℤ) (x : Errors p) (lut : LUT) :
    (lib.numerical s h hc).accumulator s center x lut = lib.accumulator s center x lut := by
  have he (i : Fin p.n) (a : AddressData p) (b : Bool) :
      column (selector (a.key i)) ((lib.numerical s h hc).generated i (s.block x i)) b =
      column (selector (a.key i)) (lib.makeKey s x i) b := by
    funext z j
    apply signed_eq
    exact (lib.generated s h hc x i z.1 z.2 b j).add_right _
  have ht (i : Fin p.n) (old : Stored) (a : AddressData p) :
      cmuxStep (lib.numerical s h hc).cmux a i old
        ((lib.numerical s h hc).generated i (s.block x i)) =
      lib.step a i old (lib.makeKey s x i) := by
    change cmuxStep lib.error _ _ _ _ = _
    rw [lib.step_eq (valid_precisions hp).2]
    by_cases hs : skip a i = true
    · simp [step, hs]
    funext b j
    rw [step, ite_eq_right hs, step, ite_eq_right hs, he]
  simp only [Numerical.accumulator, accumulator, ht]

def execute (center : ℤ) (x : Errors p) (lut : LUT) : Bool :=
  decodeWord (extracted s.highKey (lib.accumulator s center x lut))

theorem execute_eq (hp : valid p = true) (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (center : ℤ) (x : Errors p) (lut : LUT) :
    (lib.numerical s h hc).execute s center x lut = lib.execute s center x lut := by
  rw [Numerical.execute, lib.accumulator_eq s hp h hc, execute]

theorem withInput (ok : check p bits u = true) (v : InputLaw p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit)
    (rows : RowLaws p := .normal p) :
    (samplingLaw p v.measure rows).real {x | lib.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [check, Bool.and_eq_true] at hp
  simpa only [lib.execute_eq s hp.1.1.1 h hc] using (lib.numerical s h hc).withInput ok v s hu hw rows

theorem lookup (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit) :
    (idealLaw p).real {x | lib.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits :=
  lib.withInput s ok (.fresh p hf) h hc hu hw

theorem refresh (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u) (bit : Bool) :
    (idealLaw p).real {x | lib.execute s (encodeWord bit) (words x) positive ≠ bit} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [check, Bool.and_eq_true] at hp
  simpa only [lib.execute_eq s hp.1.1.1 h hc] using (lib.numerical s h hc).refresh ok hf s hu bit

theorem withMeanLaws {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (hp : valid p = true) (v : InputLaw p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit)
    (l : Forecasts s (lib.numerical s h hc).backend center lut v hp
      ((lib.numerical s h hc).bounded s hu) caps rows) :
    (samplingLaw p v.measure rows).real {x | lib.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  simp only [← lib.execute_eq s hp h hc, Numerical.execute_eq]
  exact sampledMeanLookup ok hp v rows s _ _ hw l

theorem withMeans {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (hp : valid p = true) (v : InputLaw p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    {lut : LUT} {center : ℤ} {bit : Bool} (hw : Window lut center bit)
    (l : Forecasts s (lib.numerical s h hc).backend center lut v hp
      ((lib.numerical s h hc).bounded s hu) caps) :
    (lawWith p v.measure).real {x | lib.execute s center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  simpa only [lib.execute_eq s hp h hc] using
    (lib.numerical s h hc).withMeans ok hp v s hu hw l

end Library
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier
