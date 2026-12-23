module

public import FormalProof4FHE.TFHE.PBSIdeal

@[expose] public section

/-!
# Programmable Boolean lookup

The input phase may be any 32-bit center. On the rotation grid, every
entry strictly within 1/8 of that center must give the desired output.
The table is negacyclic and the output phases are ±1/8.
-/

open MeasureTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

/-- Rotation indices are measured in steps of 2^21 high-word units.
Reading the signed extension handles wraparound at either end of the grid. -/
def Window (lut : LUT) (center : ℤ) (bit : Bool) : Prop :=
  ∀ j : ℤ, |j*2^21 - center| < 2^29 → readBit lut j = bit

theorem checkWindow_iff (lut : LUT) (center : ℤ) (bit : Bool) :
    checkWindow lut center bit = true ↔ Window lut center bit := by
  simp only [checkWindow, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h j hj => ?_, fun h _ _ hj => h _ (abs_lt.mpr hj)⟩
  rw [abs_lt] at hj
  let k := (j - center / 2^21 + 256).toNat
  have he : center / 2^21 + k - 256 = j := by unfold k; omega
  have ht := h k (by unfold k; omega)
  rw [he] at ht
  exact ht hj

theorem readBit_periodic (lut : LUT) (j z : ℤ) : readBit lut (j + 2048*z) = readBit lut j := by
  have e : position (j + 2048*z) = position j := by
    apply Fin.ext
    simp only [position]
    omega
  have h : (j + 2048*z) % 2048 = j % 2048 := by omega
  simp only [readBit, testVectorBit, e, h]

theorem readBit_eq (lut : LUT) (j : ℤ) :
    readBit lut j = if j % 2048 < 1024 then lut (position j) else !lut (position j) := by
  have he : testVectorBit j = decide (j % 2048 < 1024) := by
    unfold testVectorBit
    simp only [decide_eq_decide]
    omega
  rw [readBit, he]
  by_cases h : j % 2048 < 1024 <;> cases b : lut (position j) <;> simp [h]

theorem halves_windows (a b : Bool) :
    Window (halves a b) (2^29) a ∧ Window (halves a b) (3*2^29) b ∧
    Window (halves a b) (5*2^29) (!a) ∧ Window (halves a b) (7*2^29) (!b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j hj <;> rw [abs_lt] at hj <;> rw [readBit_eq]
  · rw [ite_eq_left (by omega), halves, ite_eq_left (by simp only [position]; omega)]
  · rw [ite_eq_left (by omega), halves, ite_eq_right (by simp only [position]; omega)]
  · rw [ite_eq_right (by omega), halves, ite_eq_left (by simp only [position]; omega)]
  · rw [ite_eq_right (by omega), halves, ite_eq_right (by simp only [position]; omega)]

variable {lut : LUT} {center j : ℤ} {bit : Bool}

theorem refreshWindow (b : Bool) : Window positive (encodeWord b) b := by
  intro j h
  rw [abs_lt] at h
  rw [readBit_eq]
  cases b <;> simp [encodeWord, positive] at * <;> omega

theorem Window.select (h : Window lut center bit) {e : ℝ}
    (hi : SamePhase ((center:ℝ) / 2^32 + e) ((j:ℝ) / 2048)) (ha : |e| < 1/8) :
    readBit lut j = bit := by
  obtain ⟨z, hz⟩ := hi
  rw [← readBit_periodic lut j z]
  apply h
  rw [abs_lt] at ha ⊢
  have he : ((j:ℝ) + 2048*z)*2^21 - center = 2^32 * e := by linarith only [hz]
  exact_mod_cast (show -((2:ℝ)^29) < ((j:ℝ) + 2048*z)*2^21 - center ∧
      ((j:ℝ) + 2048*z)*2^21 - center < 2^29 by rw [he]; constructor <;> linarith)

noncomputable section

variable {p : Params} {u bits : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Ω → ℤ} {out : Ω → Bool}

/-- The general local execution interface permits an incoming ciphertext
with any justified sub-Gaussian proxy. -/
abbrev Lookup (model : NoiseModel p u μ) (m : Ω → ℤ) (lut : LUT) :=
  LocalSteps model (fun ω => (m ω:ℝ) / 2^32) (readBit lut)

def ProgramRun.toLookup (t : ProgramRun p u μ m lut) (hp : valid p = true) :
    Lookup t.noise m lut where
  word ω := (t.rotation ω).word
  input ω := by
    change SamePhase ((m ω:ℝ) / 2^32 + running t.ks 0 ω) (t.iks ω).phase
    simpa only [running, rowSum, Finset.range_zero, Finset.sum_empty,
      add_zero, Function.comp_apply] using (t.encrypted ω).phase
  ks ω := (t.lowTrace ω).toSwitch hp
  br ω := (t.ringTrace ω).toRotation

variable {model : NoiseModel p u μ}

theorem Lookup.index (t : Lookup model m lut) (hp : valid p = true) (ω : Ω) :
    SamePhase ((m ω:ℝ) / 2^32 + model.addressError ω) (((model.addr ω).index:ℝ) / 2048) := by
  obtain ⟨z, hz⟩ := t.input ω
  obtain ⟨k, hk⟩ := (t.ks ω).finish (valid_precisions hp).1
  rw [represented_phase] at hk
  refine ⟨z+k, ?_⟩
  rw [← index_phase _ (enoughBits hp), Int.cast_add]
  unfold NoiseModel.addressError
  linarith only [hz, hk]

theorem Lookup.correct (t : Lookup model m lut) (hp : valid p = true) (ω : Ω)
    (hw : Window lut (m ω) bit) (ha : |model.addressError ω| < 1/8)
    (ho : |model.outputError ω| < 1/8) :
    decodeWord (t.word ω) = bit := by
  obtain ⟨k, hk⟩ := (t.br ω).finish (valid_precisions hp).2
  change encode (readBit lut (model.addr ω).index) + model.outputError ω =
    ((t.word ω).val : ℝ) / 2^32 + k at hk
  rw [hw.select (t.index hp ω) ha] at hk
  rw [← decodeWord_matches, ← signedPhase_add_int _ k, ← hk, unwrapped bit _ ho]
  rw [abs_lt] at ho
  cases bit <;> simp [encode] <;> linarith

theorem Lookup.bound (t : Lookup model m lut) (hp : valid p = true)
    (hw : ∀ ω, Window lut (m ω) (out ω)) :
    μ.real {ω | decodeWord (t.word ω) ≠ out ω} ≤
      μ.real {ω | 1/8 ≤ |model.addressError ω| ∨ 1/8 ≤ |model.outputError ω|} := by
  refine measureReal_mono ?_
  intro ω h
  by_contra bad
  simp only [Set.mem_ofPred_eq, not_or, not_le] at bad
  exact h (t.correct hp ω (hw ω) bad.1 bad.2)

theorem soundLookup (ok : check p bits u = true) (t : Lookup model m lut)
    (hw : ∀ ω, Window lut (m ω) (out ω)) :
    μ.real {ω | decodeWord (t.word ω) ≠ out ω} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [check, Bool.and_eq_true] at hp
  exact (t.bound hp.1.1.1 hw).trans (safe ok model)

theorem soundMeanLookup {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (l : MeanModel model caps) (t : Lookup model m lut)
    (hw : ∀ ω, Window lut (m ω) (out ω)) :
    μ.real {ω | decodeWord (t.word ω) ≠ out ω} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [checkMeans, Bool.and_eq_true] at hp
  exact (t.bound hp.1.1.1 hw).trans (safeMeans ok model l)

theorem inputLookup (ok : check p bits u = true) (v : InputLaw p)
    (s : Setup p) (f : Backend p) (hu : Bounded s f u) (hw : Window lut center bit)
    (rows : RowLaws p := .normal p) :
    (samplingLaw p v.measure rows).real {x | s.evaluate f center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [check, Bool.and_eq_true] at hp
  let t := s.run f center lut v hp.1.1.1 hu rows
  exact soundLookup (out := fun _ => bit) ok (t.toLookup hp.1.1.1) (fun _ => hw)

theorem idealLookup (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (s : Setup p) (f : Backend p) (hu : Bounded s f u) (hw : Window lut center bit) :
    (idealLaw p).real {x | s.evaluate f center (words x) lut ≠ bit} ≤ 1 / 2^bits :=
  inputLookup ok (.fresh p hf) s f hu hw

/-- The conditional means are required for the actual computation under
the input and key laws. No distribution of rounding fields is imposed. -/
abbrev Forecasts (s : Setup p) (f : Backend p) (center : ℤ) (lut : LUT)
    (v : InputLaw p) (hp : valid p = true) (hu : Bounded s f u) (caps : MeanCaps)
    (rows : RowLaws p := .normal p) :=
  MeanModel (s.run f center lut v hp hu rows).noise caps

theorem sampledMeanLookup {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (hp : valid p = true) (v : InputLaw p) (rows : RowLaws p) (s : Setup p) (f : Backend p)
    (hu : Bounded s f u) (hw : Window lut center bit)
    (l : Forecasts s f center lut v hp hu caps rows) :
    (samplingLaw p v.measure rows).real {x | s.evaluate f center (words x) lut ≠ bit} ≤ 1 / 2^bits :=
  soundMeanLookup (out := fun _ => bit) ok l
    ((s.run f center lut v hp hu rows).toLookup hp) (fun _ => hw)

theorem inputMeanLookup {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (hp : valid p = true) (v : InputLaw p) (s : Setup p) (f : Backend p)
    (hu : Bounded s f u) (hw : Window lut center bit) (l : Forecasts s f center lut v hp hu caps) :
    (lawWith p v.measure).real {x | s.evaluate f center (words x) lut ≠ bit} ≤ 1 / 2^bits :=
  sampledMeanLookup ok hp v (.normal p) s f hu hw l

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
