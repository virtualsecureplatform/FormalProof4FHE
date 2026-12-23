module

public import FormalProof4FHE.TFHE.PBSGateKey

@[expose] public section

/-! The two encrypted operands, the TFHEpp affine gate and the full
output ciphertext. Combining and bootstrapping use only the ciphertext
words and evaluation keys. The plaintext bits enter at encryption and
in the postcondition. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

namespace Gates

variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (y : Gate.Mask stock) (m : Masks) (v : Samples)

/-- A level-1 encryption on the actual 1025-word layout. -/
def encrypt (s : Setup stock) (mask : Gate.Mask stock) (bit : Bool) (e : Word) : Cipher
  | none => BitVec.ofInt 32 (Gate.bodyWord s mask bit e.val)
  | some i =>
    if h : i.val < copied stock then BitVec.ofInt 32 (mask.front ⟨i.val,h⟩)
    else BitVec.ofInt 32 (mask.rest ⟨i.val-copied stock, by unfold switched; omega⟩)

theorem encrypt_front (e : Word) (i : Fin (copied stock)) :
    encrypt s y a e (some (front admissible i)) = BitVec.ofInt 32 (y.front i) := by
  rw [encrypt, dite_eq_left (show (front admissible i).val < copied stock from i.isLt)]
  rfl

theorem encrypt_rear (e : Word) (i : Suffix) :
    encrypt s y a e (some (rear i)) = BitVec.ofInt 32 (y.rest i) := by
  have hh : ¬ (rear i).val < copied stock := by unfold rear; simp
  rw [encrypt, dite_eq_right hh]
  have hr : (⟨(rear i).val - copied stock, by simp [rear]⟩ : Suffix) = i := by
    apply Fin.ext
    simp [rear]
  rw [hr]

/-- An operand has the encoded phase plus exactly its own error word. -/
theorem encrypt_phase (e : Word) :
    Native.phase s (encrypt s y a e) ≡ encodeWord a + e.val [ZMOD 2^32] := by
  let ct := encrypt s y a e
  let loaded := loadCipher s admissible ct
  have h₁ : (∑ i, s.prefixKey i * loaded.prefixMask i) ≡
      ∑ i, s.prefixKey i * y.front i [ZMOD 2^32] := by
    apply sum_modEq
    intro i
    apply Int.ModEq.mul_left
    change ((encrypt s y a e (some (front admissible i))).toNat:ℤ) ≡ _ [ZMOD _]
    rw [encrypt_front, unsigned]
    exact Int.emod_emod _ _
  have h₂ : (∑ i, s.suffixKey i * loaded.suffixMask i) ≡
      ∑ i, s.suffixKey i * y.rest i [ZMOD 2^32] := by
    apply sum_modEq
    intro i
    apply Int.ModEq.mul_left
    change ((encrypt s y a e (some (rear i))).toNat:ℤ) ≡ _ [ZMOD _]
    rw [encrypt_rear, unsigned]
    exact Int.emod_emod _ _
  have h₃ : Gate.bodyWord s y a e.val ≡ encodeWord a + (e.val:ℤ) +
      (∑ i, s.suffixKey i * y.rest i) + ∑ i, s.prefixKey i * y.front i [ZMOD 2^32] :=
    Int.emod_emod _ _
  rw [Native.phase, dot_split s admissible, encrypt, unsigned]
  refine ((Int.ModEq.trans (Int.emod_emod _ _) h₃).sub (h₂.add h₁)).trans ?_
  rw [add_assoc (encodeWord a + (e.val:ℤ)), add_sub_cancel_right]

def gateInput : Cipher :=
  Native.combine g
    (encrypt s (leftMask s (splitMasks m).1) a v.2.1)
    (encrypt s y b v.2.2)

theorem gate_body :
    gateInput g a b s y m v none = BitVec.ofInt 32
      (((drawSetup g s y m).input (g.center a b) (values (assemble g v))).body) := by
  rw [Gates.input_body, Native.cast_mod, gateInput, Native.combine, encrypt, encrypt,
    BitVec.ofInt_add, BitVec.ofInt_add]
  simp only [BitVec.ofInt_mul]

theorem gate_front (i : Fin (copied stock)) :
    gateInput g a b s y m v (some (front admissible i)) =
      BitVec.ofInt 32 ((drawSetup g s y m).prefixMask i) := by
  rw [gateInput, Native.combine, encrypt_front, encrypt_front, BitVec.add_zero]
  change _ = BitVec.ofInt 32 (g.component _ _)
  rw [Gate.component, Native.cast_mod, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_mul]

theorem gate_rear (i : Suffix) :
    gateInput g a b s y m v (some (rear i)) =
      BitVec.ofInt 32 ((drawSetup g s y m).suffixMask i) := by
  rw [gateInput, Native.combine, encrypt_rear, encrypt_rear, BitVec.add_zero]
  change _ = BitVec.ofInt 32 (g.component _ _)
  rw [Gate.component, Native.cast_mod, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_mul]

theorem initial_eq :
    initialCipher admissible (gateInput g a b s y m v) =
      initial ((drawSetup g s y m).input (g.center a b) (values (assemble g v))) := by
  funext i
  cases i with
  | none => rw [initialCipher, gate_body, initial]
  | some i => simp only [initialCipher, gate_front, initial, Setup.input]

def run : Cipher :=
  evaluate t g (prepare t (withRing s (splitMasks m).2) v.1)
    (encrypt s (leftMask s (splitMasks m).1) a v.2.1)
    (encrypt s y b v.2.2)

theorem run_eq :
    run t g a b s y m v =
      extractCipher (Native.accumulator (t.library stock) (drawSetup g s y m) (g.center a b)
        (values (assemble g v)) positive) := by
  rw [run, evaluate_eq]
  change process _ _ _ (gateInput g a b s y m v) _ _ = _
  simp only [process, Native.accumulator, switchedWords, switching, Gates.initial_eq, gate_rear]
  rfl

/-- These values are shared across both calls in the joint theorem. -/
def sampledKey (d : Gates.StockDraw) : EvalKey :=
  prepare t (withRing (baseSetup d.1) (splitMasks d.2.2.1).2) d.2.2.2.1

def operands (d : Gates.StockDraw) : Cipher × Cipher :=
  let base := baseSetup d.1
  (encrypt base (leftMask base (splitMasks d.2.2.1).1) a d.2.2.2.2.1,
    encrypt base (rightMask d.2.1) b d.2.2.2.2.2)

def result (d : Gates.StockDraw) : Cipher :=
  evaluate t g (sampledKey t d) (operands a b d).1 (operands a b d).2

theorem result_eq (d : Gates.StockDraw) :
    result t g a b d =
      run t g a b (baseSetup d.1) (rightMask d.2.1) d.2.2.1 d.2.2.2 := rfl

/-- The unsigned 32-bit decryption phase of the output TLWE. -/
def outputPhase (d : Gates.StockDraw) : Word :=
  (BitVec.ofInt 32 (Native.phase (baseSetup d.1) (result t g a b d))).toFin

theorem output_eq (d : Gates.StockDraw) :
    outputPhase t g a b d = Gates.phase t g a b (stockSetup g d) (stockErrors g d) := by
  rw [outputPhase, result_eq, run_eq]
  let acc := Native.accumulator (t.library stock) (stockSetup g d) (g.center a b)
    (stockErrors g d) positive
  have he := Native.extract_phase (baseSetup d.1) acc
  apply Fin.ext
  change (BitVec.ofInt 32 (Native.phase (baseSetup d.1) (extractCipher acc))).toNat =
    (extracted (baseSetup d.1).highKey acc).val
  apply Int.ofNat_injective
  exact (Native.unsigned 32 _).trans (Eq.trans he
    (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (extracted (baseSetup d.1).highKey acc).isLt)))

/-- Nonnegative distance in 32-bit word units, taking the shorter arc. -/
def distance (w : Word) (bit : Bool) :=
  (roundingError ((w.val:ℤ) - encodeWord bit) 32).natAbs

theorem within_iff (w : Word) (bit : Bool) {d : ℕ} (hd : 8 < d) :
    Within w.val (encodeWord bit) (1/(d:ℝ)) ↔ distance w bit ≤ (2^32-1)/d := by
  have hd' : 0 < d := by omega
  have hv (z : ℤ) : |(z:ℝ)/2^32| < 1/(d:ℝ) ↔ z.natAbs * d ≤ 2^32-1 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^32),
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have he : |(z:ℝ)| = (z.natAbs:ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [he, ← Nat.cast_mul]
    rw [show (2:ℝ)^32 = ((2^32:ℕ):ℝ) by norm_num, Nat.cast_lt]
    omega
  rw [distance, Nat.le_div_iff_mul_le hd']
  constructor
  · rintro ⟨z,hz,h⟩
    have hr : -(2^29:ℤ) < z ∧ z < 2^29 := by
      have ht := abs_lt.mp (h.trans_le (one_div_le_one_div_of_le (by norm_num)
        (show (8:ℝ) ≤ d by exact_mod_cast hd.le)))
      exact_mod_cast (show -(2^29:ℝ) < z ∧ (z:ℝ) < 2^29 by constructor <;> linarith)
    have hh : roundingError ((w.val:ℤ) - encodeWord bit) 32 = z := by
      norm_num [Int.ModEq, roundingError, halfStep] at hz ⊢
      omega
    rw [hh]
    exact (hv _).mp h
  · intro h
    refine ⟨_, ?_, (hv _).mpr h⟩
    norm_num [Int.ModEq, roundingError, halfStep]
    omega

def violation (w : Word) (bit : Bool) : Prop :=
  decodeWord w ≠ bit ∨ ¬ Within w.val (encodeWord bit) (1/32) ∨ 134217727 < distance w bit

theorem violation_iff (w : Word) (bit : Bool) :
    violation w bit ↔ ¬ Within w.val (encodeWord bit) (1/32) := by
  have hd := within_iff w bit (show 8 < 32 by decide)
  norm_num at hd
  unfold violation
  refine ⟨fun h hn => ?_, fun hn => Or.inr (Or.inl hn)⟩
  rcases h with h|h|h
  · exact h (hn.decode (by norm_num))
  · exact h hn
  · exact (not_lt_of_ge (hd.mp (by simpa using hn))) h

variable (rows : RowLaws stock)

/-- Both level-1 inputs are sampled before `Native.combine`. Includes
the bit decision, a strict radius in turns and the corresponding
inclusive integer distance, all under the same probability budget. -/
theorem output41 :
    (Gates.stockExperiment rows).real {d |
      violation (outputPhase t g a b d) (g.truth a b)} ≤ 1/2^41 := by
  refine (measureReal_mono ?_).trans (Gates.stock41 t g a b rows)
  intro d bad
  rw [Set.mem_ofPred, violation_iff, output_eq] at bad
  exact Or.inr bad

/-- Transfer the guarantee to a primitive draw on any probability space. -/
theorem source41 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : Ω → Gates.StockDraw}
    (hd : HasLaw d (Gates.stockExperiment rows) μ) :
    μ.real {ω | violation (outputPhase t g a b (d ω)) (g.truth a b)} ≤ 1/2^41 := by
  rw [hd.measureReal_eq (p := fun v => violation (outputPhase t g a b v) (g.truth a b))
    ((Set.to_countable _).measurableSet)]
  exact output41 t g a b rows

theorem output40 :
    (Gates.stockExperiment rows).real {d |
      violation (outputPhase t g a b d) (g.truth a b)} ≤ 1/2^40 :=
  (output41 t g a b rows).trans (by norm_num)

theorem nand40 :
    (Gates.stockExperiment rows).real {d |
      violation (outputPhase t .nand a b d) (!(a && b))} ≤ 1/2^40 :=
  output40 t .nand a b rows

theorem xor40 :
    (Gates.stockExperiment rows).real {d |
      violation (outputPhase t .xorGate a b d) (a != b)} ≤ 1/2^40 :=
  output40 t .xorGate a b rows

/-- Any dependence across the two calls is allowed. The individual
marginals must still be fresh-input experiments for fixed bits. -/
theorem pair40 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Ω → Gates.StockDraw} (other : Gate) (c d : Bool)
    (hx : HasLaw x (Gates.stockExperiment rows) μ) (hy : HasLaw y (Gates.stockExperiment rows) μ) :
    μ.real {ω | violation (outputPhase t g a b (x ω)) (g.truth a b) ∨
      violation (outputPhase t other c d (y ω)) (other.truth c d)} ≤ 1/2^40 :=
  (measureReal_union_le _ _).trans ((add_le_add
    (source41 t g a b rows hx) (source41 t other c d rows hy)).trans (by norm_num))

/-- Both computations use exactly the same ciphertexts, secret,
switching key and bootstrapping key. Neither consumes the other's output. -/
theorem nandXor40 :
    (Gates.stockExperiment rows).real {v |
      violation (outputPhase t .nand a b v) (!(a && b)) ∨
      violation (outputPhase t .xorGate a b v) (a != b)} ≤ 1/2^40 :=
  pair40 t .nand a b rows .xorGate a b HasLaw.id HasLaw.id

end Gates
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
