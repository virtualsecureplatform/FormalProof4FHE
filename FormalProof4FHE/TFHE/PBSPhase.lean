module

public import FormalProof4FHE.TFHE.PBSConditional
public import FormalProof4FHE.TFHE.PBSLUT

@[expose] public section

/-!
# Phase identities and integer decisions

The low phase is body minus mask dot binary key. TFHEpp rotates the
constant test vector by the negative of the corrected phase index. At
extraction index zero, the signed torus test is strict. These facts fix
the two different tie conventions in bootstrap.
-/

open MeasureTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

variable {p : Params} {u bits : ℕ}

/-- Integer rounding with ties up, before modular reduction. -/
def nearest (x : ℤ) (d : ℕ) : ℤ := (x + halfStep d) / (2:ℤ)^d

def rounded (x : ℤ) (d : ℕ) : ℤ := nearest x d * (2:ℤ)^d

theorem rounded_eq (x : ℤ) (d : ℕ) : rounded x d = x - roundingError x d := by
  rw [roundingError_eq]
  unfold rounded nearest
  push_cast
  ring

def SwitchData.phase (s : SwitchData p) : ℝ :=
  ((s.body : ℝ) - (∑ i, (s.prefixKey i : ℝ) * s.prefixMask i) -
    (∑ i, (s.suffixKey i : ℝ) * s.suffix i)) / 2^32

/-- Phase of the represented input before adding the errors of the selected
switching-key entries. -/
def SwitchData.represented (s : SwitchData p) : ℝ :=
  ((rounded s.body (32 - p.lowBits) : ℝ) -
    (∑ i, (s.prefixKey i : ℝ) * rounded (s.prefixMask i) (32 - p.lowBits)) -
    (∑ i, (s.suffixKey i : ℝ) * rounded (s.suffix i) (32 - p.ksRows * p.ksBits))) / 2^32

theorem represented_phase (s : SwitchData p) :
    s.represented = s.phase + switchError s := by
  simp only [SwitchData.represented, SwitchData.phase, switchError, rounded_eq,
    Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  ring

def AddressData.phase (a : AddressData p) : ℝ :=
  ((a.body : ℝ) - ∑ i, (if a.key i then (1:ℝ) else 0) * a.mask i) / 2^p.lowBits

def AddressData.index (a : AddressData p) : ℤ :=
  nearest (a.body - a.correction.tdiv 2) (p.lowBits - 11) -
    ∑ i, (if a.key i then (1:ℤ) else 0) * nearest (a.mask i) (p.lowBits - 11)

theorem index_phase (a : AddressData p) (h : 11 ≤ p.lowBits) :
    a.phase + modSwitchError a = (a.index : ℝ) / 2048 := by
  let d := p.lowBits - 11
  have hden : (2:ℝ)^p.lowBits = 2048 * 2^d := by
    have he : p.lowBits = 11 + d := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
  have he : ((a.index : ℝ) * 2^d) / 2^p.lowBits = (a.index : ℝ) / 2048 := by
    rw [hden]
    field_simp
  rw [← he]
  unfold AddressData.phase modSwitchError AddressData.index d
  simp only [AddressData.res, roundingError_eq, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Int.cast_sum, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, nearest, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, mul_assoc]
  ring

theorem signedPhase_add_int (x : ℝ) (z : ℤ) : signedPhase (x + z) = signedPhase x := by
  unfold signedPhase
  rw [add_right_comm x, Int.floor_add_intCast, Int.cast_add]
  ring

private theorem phase_grid (i : ℤ) (q : ℕ) (hq : 0 < q) :
    signedPhase ((i:ℝ) / q) = signedPhase (((i % q : ℤ) : ℝ) / q) := by
  have he : (i:ℝ)/q = ((i % q : ℤ) : ℝ) / q + ((i / q : ℤ) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_mul_ediv i (q:ℤ))
    push_cast at h
    field_simp
    linarith
  rw [he, signedPhase_add_int]

theorem testVector_matches (index : ℤ) :
    decide (0 ≤ signedPhase ((index:ℝ) / 2048)) = testVectorBit index := by
  have he := phase_grid index 2048 (by decide)
  norm_num only [Nat.cast_ofNat] at he
  rw [he]
  have hlo : (0:ℝ) ≤ (↑(index % 2048) : ℝ) := by
    exact_mod_cast Int.emod_nonneg index (by decide : (2048:ℤ) ≠ 0)
  have hhi : (↑(index % 2048) : ℝ) < 2048 := by
    exact_mod_cast Int.emod_lt_of_pos index (by decide : (0:ℤ) < 2048)
  unfold testVectorBit signedPhase
  by_cases h : index % 2048 < 1024
  · have h' : (↑(index % 2048) : ℝ) < 1024 := by exact_mod_cast h
    have hf : ⌊(↑(index % 2048) : ℝ) / 2048 + 1/2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [hf, Int.cast_zero, decide_eq_true (by linarith)]
    exact (decide_eq_true (by omega)).symm
  · have h' : (1024:ℝ) ≤ (↑(index % 2048) : ℝ) := by exact_mod_cast le_of_not_gt h
    have hf : ⌊(↑(index % 2048) : ℝ) / 2048 + 1/2⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [hf, Int.cast_one, decide_eq_false (by linarith)]
    exact (decide_eq_false (by omega)).symm

/-- Positive after signed 32-bit reinterpretation. -/
def decodeWord (w : Fin (2^32)) : Bool := decide (0 < w.val ∧ w.val < 2^31)

theorem decodeWord_matches (w : Fin (2^32)) :
    decide (0 < signedPhase ((w.val:ℝ) / 2^32)) = decodeWord w := by
  have hlo : 0 ≤ (w.val:ℝ) := by positivity
  have hhi : (w.val:ℝ) < 2^32 := by exact_mod_cast w.isLt
  unfold decodeWord signedPhase
  by_cases h : w.val < 2^31
  · have h' : (w.val:ℝ) < 2^31 := by exact_mod_cast h
    have hf : ⌊(w.val:ℝ) / 2^32 + 1/2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [hf, Int.cast_zero, sub_zero]
    simp only [h, and_true, Nat.cast_pos, div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2^32)]
  · have h' : (2:ℝ)^31 ≤ w.val := by exact_mod_cast le_of_not_gt h
    have hf : ⌊(w.val:ℝ) / 2^32 + 1/2⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [hf, Int.cast_one, decide_eq_false (by linarith)]
    simp only [h, and_false, decide_false]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m : NoiseModel p u μ} {message : Ω → Bool}

/-- Interface to a concrete execution. The equations express equality of
torus phases modulo one. The input is a signed Boolean encoding. The row
errors of IKS and the final extracted phase must correspond to the same
execution. -/
structure PhaseTrace (m : NoiseModel p u μ) (message : Ω → Bool) where
  word : Ω → Fin (2^32)
  input : ∀ ω, ∃ z : ℤ, encode (message ω) + m.ks.partialSum 0 ω = (m.iks ω).phase + z
  switched : ∀ ω, ∃ z : ℤ, (m.iks ω).represented +
    (m.ks.partialSum (ksTerms p) ω - m.ks.partialSum 0 ω) = (m.addr ω).phase + z
  extracted : ∀ ω, ∃ z : ℤ, encode (testVectorBit (m.addr ω).index) + m.outputError ω =
    ((word ω).val : ℝ) / 2^32 + z

theorem PhaseTrace.matches (t : PhaseTrace m message) (h : 11 ≤ p.lowBits) (ω : Ω) :
    bootstrap (message ω) (m.addressError ω) (m.outputError ω) = decodeWord (t.word ω) := by
  obtain ⟨i, hi⟩ := t.input ω
  obtain ⟨j, hj⟩ := t.switched ω
  obtain ⟨k, hk⟩ := t.extracted ω
  rw [represented_phase] at hj
  have he : encode (message ω) + m.addressError ω =
      ((m.addr ω).index : ℝ) / 2048 + ((i+j : ℤ) : ℝ) := by
    rw [← index_phase _ h, Int.cast_add]
    unfold NoiseModel.addressError
    linarith
  unfold bootstrap
  rw [he, signedPhase_add_int, testVector_matches]
  dsimp only
  rw [hk, signedPhase_add_int, decodeWord_matches]

theorem enoughBits (h : valid p = true) : 11 ≤ p.lowBits := by
  unfold valid at h
  exact le_trans (by decide : 11 ≤ 12) (of_decide_eq_true h).2.2.1

theorem soundWords (ok : check p bits u = true) (t : PhaseTrace m message) :
    μ.real {ω | decodeWord (t.word ω) ≠ message ω} ≤ 1 / 2^bits := by
  have h := ok
  simp only [check, Bool.and_eq_true] at h
  simpa only [t.matches (enoughBits h.1.1.1)] using sound ok m message

theorem soundMeanWords {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (l : MeanModel m caps) (t : PhaseTrace m message) :
    μ.real {ω | decodeWord (t.word ω) ≠ message ω} ≤ 1 / 2^bits := by
  have h := ok
  simp only [checkMeans, Bool.and_eq_true] at h
  simpa only [t.matches (enoughBits h.1.1.1)] using soundMeans ok m l message

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
