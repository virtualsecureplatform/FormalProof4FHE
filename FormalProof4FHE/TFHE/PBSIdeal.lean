module

public import FormalProof4FHE.TFHE.PBSTape

@[expose] public section

/-!
# Failure bound for the one-shot product experiment

Fix the message, masks and secrets. Sample the input error independently
of all evaluation-key errors, each with a certified law. The addresses
and digits are the actual values computed by the word program. Neither
their distributions nor any conditional row-noise laws are hypotheses.
-/

open MeasureTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {p : Params} {u bits : ℕ}

/-- Entries beyond the length of the walk are never read. -/
def switchSlot (k : ℕ) (j : Fin (halfStep p.ksBits)) : Slot p :=
  if h : k < ksTerms p then some (.inl (⟨k,h⟩,j)) else none

def ringSlot (k : ℕ) (_ : Unit) : Slot p :=
  if h : k < brTerms p then some (.inr ⟨k,h⟩) else none

namespace Setup

variable (s : Setup p) (f : Backend p) (center : ℤ) (lut : LUT)
  (v : InputLaw p)

def switches (hp : valid p = true) (rows : RowLaws p) :
    SampleTable (samplingLaw p v.measure rows) (Fin (halfStep p.ksBits)) (ksTerms p) p.lowBits 1 p.keySD
      (quantize 32 ∘ fun x => x none) := by
  refine fromTape rows _ _ _ _ rows.ks _ switchSlot (s.pick hp)
    (fun k _ => -(digitSign (s.switchDigit k) : ℝ))
    ((quantize_measurable _).comp (measurable_pi_apply _)) (fun _ => measurable_const)
    ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ _ _ => rfl)
  · intro k _ _
    rw [abs_neg]
    exact_mod_cast digitSign_le _
  · intro k hk j
    rw [switchSlot, dite_eq_left hk]
    rfl
  · intro k hk j i hi
    simp [switchSlot, hk, hi.trans hk, Fin.ext_iff, hi.ne]
  · intro k hk j x y h
    exact congrArg (quantize 32) (h none (by simp [switchSlot, hk]))

def rotations (rows : RowLaws p) :
    SampleTable (samplingLaw p v.measure rows) Unit (brTerms p) 32 (maxDigit p) p.bkSD (fun _ => 0) := by
  refine fromTape rows _ _ _ _ rows.br _ ringSlot (fun _ => ())
    (fun k x => (s.multiplier f center lut (words x) k : ℝ)) measurable_const
    (fun k => words_compute (fun x => (s.multiplier f center lut x k : ℝ)))
    (fun k _ x => s.multiplier_le f center lut (words x) k) ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_
  · intro k hk j
    rw [ringSlot, dite_eq_left hk]
    rfl
  · intro k hk j i hi
    simp [ringSlot, hk, hi.trans hk, Fin.ext_iff, hi.ne]
  · intro k hk j x y h i hi
    rw [ringSlot, dite_eq_left hk] at h
    exact congrArg Int.cast (s.predictable f center lut h.words_eq i hi)

def run (hp : valid p = true) (hu : Bounded s f u) (rows : RowLaws p := .normal p) :
    ProgramRun p u (samplingLaw p v.measure rows) (fun _ => center) lut where
  incoming := v
  input x := x none
  law := drawLaw rows none
  iks x := s.input center (words x)
  addr x := s.address center (words x)
  low x := s.low center (words x)
  rotation x := s.rotation f center (words x) lut hu
  ks := s.switches v hp rows
  br := s.rotations f center lut v rows
  encrypted x := s.encrypted center (words x) _ rfl
  ks_pick x i r := congrArg slot (s.switchDigit_eq i r)
  ks_sign x i r := congrArg (fun d => -(digitSign d : ℝ)) (s.switchDigit_eq i r)
  ks_sample x i r j := by
    change sampleWord p.lowBits (x (switchSlot (p := p) (i.val*p.ksRows+r.val) j)) ≡
      switchRowError s.key (s.rows (words x) i) (s.suffixKey i) r j.val [ZMOD 2^p.lowBits]
    rw [← ksNumber_val, switchSlot, dite_eq_left (ksNumber i r).isLt]
    exact s.row_phase (words x) i r j
  br_weight x i b r h := congrArg Int.cast (s.multiplier_eq f center lut (words x) i b r h)
  br_sample x i b r h := by
    change sampleWord 32 (x (ringSlot (p := p) (brIndex (p := p) i b r h) ())) ≡
      projection s.highKey (extend (s.block (words x) i b r)) h.val [ZMOD 2^32]
    rw [← brNumber_val, ringSlot, dite_eq_left (brNumber (p := p) i b r h).isLt]
    exact encryptZero_phase s.highKey (s.ringMask i b r)
      (fun a => words x (some (.inr (brNumber (p := p) i b r a)))) h

end Setup

/-- Arbitrary fixed keys and masks, an independent input law with the
given proxy, and any causal perturbation within the phase allowance. -/
theorem soundInput (ok : check p bits u = true) (v : InputLaw p)
    (s : Setup p) (f : Backend p) (hu : Bounded s f u) (bit : Bool) :
    (lawWith p v.measure).real {x | s.result f bit (words x) ≠ bit} ≤ 1 / 2^bits := by
  have h := ok
  simp only [check, Bool.and_eq_true] at h
  exact soundRun (message := fun _ => bit) ok (s.run f (encodeWord bit) positive v h.1.1.1 hu)

/-- Specialize to a fresh level-1 TLWE input. -/
theorem soundIdeal (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (s : Setup p) (f : Backend p) (hu : Bounded s f u) (bit : Bool) :
    (idealLaw p).real {x | s.result f bit (words x) ≠ bit} ≤ 1 / 2^bits :=
  soundInput ok (.fresh p hf) s f hu bit

/-- Exact negacyclic arithmetic has zero backend error. -/
theorem soundExact (ok : check p bits u = true) (hf : p.inputMSE = p.bkSD^2)
    (s : Setup p) (bit : Bool) :
    (idealLaw p).real {x | s.result 0 bit (words x) ≠ bit} ≤ 1 / 2^bits :=
  soundIdeal ok hf s 0 (exactBounded s u) bit

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
