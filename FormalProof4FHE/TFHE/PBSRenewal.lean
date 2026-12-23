module

public import FormalProof4FHE.TFHE.PBSNative
public import FormalProof4FHE.TFHE.PBSSearch

@[expose] public section

/-!
# A tighter output contract for conventional PBS

One may reserve part of the address margin for an already present, bounded
input error and require a smaller error after extraction. The same bound
then applies to the output of a successful step and to each operand of the
next step. The probability calculation is over fresh error draws for this
call. It does not justify adaptive reuse of the noisy evaluation keys.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {p : Params} {u bits w d : ℕ} {lut : LUT} {center : ℤ} {bit : Bool}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem tighter {radius proxy q : ℚ} {v : ℝ≥0} {X D : Ω → ℝ}
    (ok : fits bits (radius + (1/8 - q)) proxy = true) (hv : (v : ℝ) = proxy)
    (hx : HasSubgaussianMGF X v μ) (hd : ∀ ω, |D ω| ≤ (radius : ℝ)) :
    μ.real {ω | (q : ℝ) ≤ |X ω + D ω|} ≤ 1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (oneSide ok hv hx) (oneSide ok hv hx.neg)))
  intro ω h
  change (q : ℝ) ≤ |X ω + D ω| at h
  refine le_abs.mp (show 1/8 - ((radius + (1/8 - q):ℚ):ℝ) ≤ |X ω| from ?_)
  push_cast
  linarith [abs_add_le (X ω) (D ω), hd ω]

variable [StandardBorelSpace Ω]

theorem renewSafe (ok : (Search.Goal.renew w d).check p bits u = true)
    (m : NoiseModel p u μ) {e : ℤ} (he : |(e:ℝ)/2^32| ≤ (w:ℝ)/d) :
    μ.real {ω | 1/8 ≤ |m.addressError ω + (e:ℝ)/2^32| ∨ 1/(d:ℝ) ≤ |m.outputError ω|} ≤
      1 / 2^bits := by
  simp only [Search.Goal.check, Search.Goal.address, Search.Goal.output, Bool.and_eq_true] at ok
  have ha : μ.real {ω | 1/8 ≤ |m.addressError ω + (e:ℝ)/2^32|} ≤
      1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
    simp only [NoiseModel.addressError, add_assoc]
    refine bothSigns ok.1.2 ?_ m.ks.finish ?_
    · rw [NNReal.coe_add, NNReal.coe_mul, m.input_eq]; simp [addressProxy]
    · intro ω
      unfold addressRadius
      push_cast
      rw [← add_assoc]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (switchError_le (m.iks ω)) (modSwitchError_le (m.addr ω)))) he)
  have hb : μ.real {ω | 1/(d:ℝ) ≤ |m.outputError ω|} ≤
      1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
    rw [show 1/(d:ℝ) = ((1/(d:ℚ):ℚ):ℝ) by push_cast; rfl]
    unfold NoiseModel.outputError
    refine tighter ok.2 ?_ m.br.finish ?_
    · rw [NNReal.coe_add, NNReal.coe_mul]; simp [outputProxy]
    · exact fun ω => rotationError_le (m.rotation ω)
  refine (measureReal_union_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Circular distance, with the center in 32-bit units and the radius
in turns. The strict inequality keeps either decoding boundary outside. -/
def Within (phase center : ℤ) (radius : ℝ) : Prop :=
  ∃ e : ℤ, phase ≡ center + e [ZMOD 2^32] ∧ |(e:ℝ)/2^32| < radius

theorem Within.decode {word : Fin (2^32)} {r : ℝ}
    (h : Within word.val (encodeWord bit) r) (hr : r ≤ 1/8) : decodeWord word = bit := by
  obtain ⟨e, hm, he⟩ := h
  have he' := abs_lt.mp (he.trans_le hr)
  have hn : -(2^29:ℤ) < e ∧ e < 2^29 := by
    exact_mod_cast (show -(2^29:ℝ) < e ∧ (e:ℝ) < 2^29 by constructor <;> linarith)
  rw [Int.ModEq] at hm
  cases bit <;> simp only [encodeWord, ite_true, Bool.false_eq_true, ite_false, decodeWord,
    decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

theorem Within.sign {word : Fin (2^32)}
    (h : Within word.val (encodeWord bit) (1/(d:ℝ))) (hd : 8 < d) :
    decodeWord word = bit :=
  h.decode (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd.le))

theorem Lookup.close {model : NoiseModel p u μ} {e : ℤ}
    (t : Lookup model (fun _ => center+e) lut) (hp : valid p = true) (ω : Ω)
    (hw : Window lut center bit) (ha : |model.addressError ω + (e:ℝ)/2^32| < 1/8)
    (ho : |model.outputError ω| < 1/(d:ℝ)) :
    Within (t.word ω).val (encodeWord bit) (1/(d:ℝ)) := by
  have hi := t.index hp ω
  rw [Int.cast_add, add_div, add_right_comm _ _ (model.addressError ω), add_assoc] at hi
  obtain ⟨k, hk⟩ := (t.br ω).finish (valid_precisions hp).2
  change encode (readBit lut (model.addr ω).index) + model.outputError ω =
    ((t.word ω).val : ℝ) / 2^32 + k at hk
  rw [hw.select hi ha, show encode bit = (encodeWord bit:ℝ)/2^32 by
    cases bit <;> norm_num [encodeWord, encode]] at hk
  refine ⟨(t.word ω).val - encodeWord bit + k*2^32, ?_, ?_⟩
  · rw [Int.ModEq]; omega
  · push_cast
    convert ho using 2
    linarith only [hk]

theorem renewalLookup {model : NoiseModel p u μ} {e : ℤ}
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (t : Lookup model (fun _ => center+e) lut) (hw : Window lut center bit)
    (he : |(e:ℝ)/2^32| ≤ (w:ℝ)/d) :
    μ.real {ω | ¬ Within (t.word ω).val (encodeWord bit) (1/(d:ℝ))} ≤ 1 / 2^bits := by
  refine le_trans (measureReal_mono ?_) (renewSafe ok model he)
  simp only [Search.Goal.check, Bool.and_eq_true] at ok
  intro ω h
  by_contra bad
  simp only [Set.mem_ofPred_eq, not_or, not_le] at bad
  exact h (t.close ok.1.1.1.2 ω hw bad.1 bad.2)

/-- The input may have both a bounded deterministic deviation and an
independent random error with the certified proxy. -/
theorem renewalInput (ok : (Search.Goal.renew w d).check p bits u = true)
    (v : InputLaw p) (s : Setup p) (f : Backend p) (hu : Bounded s f u)
    (rows : RowLaws p) (hw : Window lut center bit) {e : ℤ} (he : |(e:ℝ)/2^32| ≤ (w:ℝ)/d) :
    (samplingLaw p v.measure rows).real {x | ¬ Within
      (extracted s.highKey (s.acc f (center+e) (words x) lut p.n)).val
      (encodeWord bit) (1/(d:ℝ))} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [Search.Goal.check, Bool.and_eq_true] at hp
  let t := s.run f (center+e) lut v hp.1.1.1.2 hu rows
  exact renewalLookup ok (t.toLookup hp.1.1.1.2) hw he

open FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

variable {k c : ℕ} {ε : ℝ} {conv : Conversion}

theorem Fourier.Library.renewal (lib : Library p) (s : Setup p)
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (v : InputLaw p) (rows : RowLaws p) (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (hu : componentBudget p k c ≤ u) (hw : Window lut center bit)
    {e : ℤ} (he : |(e:ℝ)/2^32| ≤ (w:ℝ)/d) :
    (samplingLaw p v.measure rows).real {x | ¬ Within
      (extracted s.highKey (lib.accumulator s (center+e) (words x) lut)).val
      (encodeWord bit) (1/(d:ℝ))} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [Search.Goal.check, Bool.and_eq_true] at hp
  simp only [← lib.accumulator_eq s hp.1.1.1.2 h hc, Numerical.accumulator_eq]
  exact renewalInput ok v s _ ((lib.numerical s h hc).bounded s hu) rows hw he

theorem Native.renewal (lib : Library p) (s : Setup p)
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (hl : p.lowBits = 16) (hn : 0 < switched p) (v : InputLaw p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (hu : componentBudget p k c ≤ u) (hw : Window lut center bit)
    {e : ℤ} (he : |(e:ℝ)/2^32| ≤ (w:ℝ)/d) :
    (samplingLaw p v.measure rows).real {x | ¬ Within
      (extracted s.highKey (Native.accumulator lib s (center+e) (words x) lut)).val
      (encodeWord bit) (1/(d:ℝ))} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [Search.Goal.check, Bool.and_eq_true] at hp
  simp only [Native.accumulator_eq lib s hp.1.1.1.2 hl hn]
  exact lib.renewal s ok v rows h hc hu hw he

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
