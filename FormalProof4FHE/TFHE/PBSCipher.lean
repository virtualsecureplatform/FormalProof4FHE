module

public import FormalProof4FHE.TFHE.PBSRenewal
public import FormalProof4FHE.TFHE.PBSGates

@[expose] public section

/-!
# Bootstrapping an arbitrary level-1 ciphertext

The input and output are TLWEs with 1024 mask words and one body.
Only the proof uses the phase of the input. Switching starts directly
from the supplied words. All error bounds are conditional on this input
and over the draws making the evaluation keys for this step.
-/

open MeasureTheory ProbabilityTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native

noncomputable section

open FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

variable {p : Params} {bits u w d : ℕ} {lut : LUT} {center : ℤ} {bit : Bool}

/-- The body has index `none` and the mask has indices `some i`. -/
abbrev Cipher := Option Index → High

def phase (s : Setup p) (ct : Cipher) : ℤ :=
  (ct none).toNat - ∑ i, s.highKey i * ((ct (some i)).toNat:ℤ)

def extractCipher (acc : Stored) : Cipher
  | none => BitVec.ofInt 32 (acc true 0)
  | some i => extract acc i

theorem extract_phase (s : Setup p) (acc : Stored) :
    phase s (extractCipher acc) ≡ (extracted s.highKey acc).val [ZMOD 2^32] := by
  refine Int.ModEq.trans ?_ (reduce_mod _)
  unfold phase
  simp only [extractCipher, extract_eq, unsigned]
  refine Int.ModEq.sub (Int.emod_emod _ _) (sum_modEq fun i => ?_)
  exact Int.ModEq.mul_left _ (Int.emod_emod _ _)

theorem copied_bound (hp : valid p = true) : copied p ≤ 1024 := by
  unfold valid at hp
  exact (copied_le p).trans (of_decide_eq_true hp).2.1

def front (hp : valid p = true) (i : Fin (copied p)) : Index :=
  Fin.castLE (copied_bound hp) i

def rear (i : Fin (switched p)) : Index :=
  ⟨copied p + i.val, by have hi := i.isLt; unfold switched at hi; omega⟩

def loadCipher (s : Setup p) (hp : valid p = true) (ct : Cipher) : Setup p :=
  { s with
    prefixMask := fun i => (ct (some (front hp i))).toNat
    suffixMask := fun i => (ct (some (rear i))).toNat }

theorem dot_split (s : Setup p) (hp : valid p = true) (ct : Cipher) :
    (∑ i, s.highKey i * ((ct (some i)).toNat:ℤ)) =
      (∑ i, s.suffixKey i * (loadCipher s hp ct).suffixMask i) +
        (∑ i, s.prefixKey i * (loadCipher s hp ct).prefixMask i) := by
  let f (i : Index) := s.highKey i * ((ct (some i)).toNat:ℤ)
  have he : copied p + switched p = 1024 := Nat.add_sub_of_le (copied_bound hp)
  let shift := finCongr he
  have h := Fintype.sum_equiv shift (fun i => f (shift i)) f (fun _ => rfl)
  rw [Fin.sum_univ_add] at h
  rw [add_comm]
  refine h.symm.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_))
  · intro i _
    change s.highKey (front hp i) * _ = _
    rw [Setup.highKey, dite_eq_left (show (front hp i).val < copied p from i.isLt)]
    rfl
  · intro i _
    change s.highKey (rear i) * _ = _
    have hh : ¬ (rear i).val < copied p := by unfold rear; simp
    rw [Setup.highKey, dite_eq_right hh]
    have hr : (⟨(rear i).val - copied p, by simp [rear]⟩ : Fin (switched p)) =
        i := by apply Fin.ext; simp [rear]
    rw [hr]
    rfl

theorem input_body (s : Setup p) (hp : valid p = true) (ct : Cipher)
    (hm : phase s ct ≡ center [ZMOD 2^32]) {x : Errors p} (hx : x none = 0) :
    ((loadCipher s hp ct).input center x).body = (ct none).toNat := by
  simp only [phase, dot_split s hp ct] at hm
  have hd := hm.add_right ((∑ i, s.suffixKey i * (loadCipher s hp ct).suffixMask i) +
    (∑ i, s.prefixKey i * (loadCipher s hp ct).prefixMask i))
  rw [sub_add_cancel, ← add_assoc center] at hd
  rw [Setup.input, hx, add_zero]
  rw [Int.ModEq] at hd
  refine hd.symm.trans (Int.emod_eq_of_lt (Int.natCast_nonneg _) ?_)
  exact_mod_cast (ct none).isLt

def initialCipher (hp : valid p = true) (ct : Cipher) : LowVector p
  | none => narrow (ct none)
  | some i => if h : i.val < copied p then narrow (ct (some (front hp ⟨i.val,h⟩))) else 0

theorem toInt_word (a : High) : BitVec.ofInt 32 a.toNat = a := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem initial_cipher (s : Setup p) (hp : valid p = true) (ct : Cipher)
    (hm : phase s ct ≡ center [ZMOD 2^32]) {x : Errors p} (hx : x none = 0) :
    initial ((loadCipher s hp ct).input center x) = initialCipher hp ct := by
  funext i
  cases i with
  | none => rw [initial, input_body s hp ct hm hx, toInt_word, initialCipher]
  | some i => simp only [initial, initialCipher, Setup.input, loadCipher, toInt_word]

def process (lib : Library p) (s : Setup p) (hp : valid p = true) (ct : Cipher)
    (x : Errors p) (lut : LUT) : Cipher :=
  let v := states (initialCipher hp ct) (fun (i : Fin (switched p)) old =>
    switchOne old (ct (some (rear i))) (s.rows x i)) (switched p)
  extractCipher (states (start v lut) (fun i old =>
    step lib (s.key i) (maskIndex (v (some i))) old (makeKey lib s x i)) p.n)

theorem process_eq (lib : Library p) (s : Setup p) (hp : valid p = true) (ct : Cipher)
    (hm : phase s ct ≡ center [ZMOD 2^32]) {x : Errors p} (hx : x none = 0) (lut : LUT) :
    process lib s hp ct x lut =
      extractCipher (accumulator lib (loadCipher s hp ct) center x lut) := by
  simp only [process, accumulator, switchedWords, switching, initial_cipher s hp ct hm hx]
  simp only [loadCipher, toInt_word]
  rfl

/-- The input word already contains the whole input error. Zero
additional error fits every allowed nonnegative proxy. -/
def fixedInput (hp : valid p = true) : InputLaw p where
  measure := Measure.dirac 0
  prob := inferInstance
  proxy := Real.toNNReal p.inputMSE
  value := by
    unfold valid at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hv⟩ := of_decide_eq_true hp
    exact Real.coe_toNNReal _ (by exact_mod_cast hv)
  estimate := by
    constructor
    · intro t
      exact integrable_dirac (by finiteness)
    · intro t
      simp only [mgf, integral_dirac, show quantize 32 0 = 0 by simp [quantize], mul_zero,
        Real.exp_zero, Real.one_le_exp_iff]
      positivity

abbrev keyLaw (rows : RowLaws p) := samplingLaw p (Measure.dirac 0) rows

theorem fixed_input (rows : RowLaws p) :
    ∀ᵐ x ∂keyLaw rows, words x none = 0 := by
  have h : HasLaw (fun x : Tape p => x none) (Measure.dirac 0) (keyLaw rows) :=
    drawLaw (ν := Measure.dirac 0) rows none
  have hz : ∀ᵐ x ∂keyLaw rows, x none = 0 := by
    rw [← ae_map_iff h.aemeasurable (p := fun r => r = 0) (by simp), h.map_eq]
    simp
  filter_upwards [hz] with x hx
  simp [words, hx, sampleWord, integerPart]

theorem close_congr {a b : ℤ} {r : ℝ} (h : a ≡ b [ZMOD 2^32]) :
    Within a center r ↔ Within b center r := by
  unfold Within
  exact exists_congr fun _ => and_congr_left' ⟨fun ht => h.symm.trans ht, fun ht => h.trans ht⟩

variable {k c : ℕ} {ε : ℝ} {conv : Conversion}

/-- Uniform over fixed input ciphertexts and all secrets and masks.
The new switching and ring-row errors are the only random coordinates. -/
theorem restores (lib : Library p) (s : Setup p) (hp : valid p = true)
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (hl : p.lowBits = 16) (hn : 0 < switched p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (hu : componentBudget p k c ≤ u) (hw : Window lut center bit)
    (ct : Cipher) (hi : Within (phase s ct) center ((w:ℝ)/d)) :
    (keyLaw rows).real {x | ¬ Within (phase s (process lib s hp ct (words x) lut))
      (encodeWord bit) (1/(d:ℝ))} ≤ 1 / 2^bits := by
  obtain ⟨e, hm, he⟩ := hi
  refine le_trans (le_of_eq (measureReal_congr ?_))
    (renewal lib (loadCipher s hp ct) ok hl hn (fixedInput hp) rows h hc hu hw he.le)
  filter_upwards [fixed_input rows] with x hx
  simp only [process_eq lib s hp ct hm hx lut, close_congr (extract_phase s _)]
  rfl

/-- The affine level-1 gate precomputation with modular multiplication,
including the offset on the body alone. -/
def combine (g : Gate) (x y : Cipher) : Cipher := fun i =>
  BitVec.ofInt 32 g.form.left * x i + BitVec.ofInt 32 g.form.right * y i +
    match i with
    | none => BitVec.ofInt 32 (g.form.offset * 2^29)
    | some _ => 0#32

theorem combine_eq (g : Gate) (x y : Cipher) (i : Option Index) :
    ((combine g x y i).toNat:ℤ) ≡
      g.form.left * (x i).toNat + g.form.right * (y i).toNat +
        (if i.isNone then g.form.offset * 2^29 else 0) [ZMOD 2^32] := by
  have h : combine g x y i = BitVec.ofInt 32
      (g.form.left * (x i).toNat + g.form.right * (y i).toNat +
        (if i.isNone then g.form.offset * 2^29 else 0)) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_mul,
      toInt_word, toInt_word]
    cases i <;> rfl
  rw [h, unsigned]
  exact Int.emod_emod _ _

theorem phase_combined (s : Setup p) (g : Gate) (x y : Cipher) :
    phase s (combine g x y) ≡
      g.form.left * phase s x + g.form.right * phase s y + g.form.offset * 2^29 [ZMOD 2^32] := by
  have hc : (∑ i, s.highKey i * ((combine g x y (some i)).toNat:ℤ)) ≡
      g.form.left * (∑ i, s.highKey i * ((x (some i)).toNat:ℤ)) +
      g.form.right * (∑ i, s.highKey i * ((y (some i)).toNat:ℤ)) [ZMOD 2^32] := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_modEq
    intro i
    have hi := combine_eq g x y (some i)
    simp only [Option.isNone, Bool.false_eq_true, ite_false, add_zero] at hi
    exact (hi.mul_left _).trans (by ring_nf; exact Int.ModEq.refl _)
  unfold phase
  refine ((combine_eq g x y none).sub hc).trans ?_
  simp only [Option.isNone, ite_true]
  ring_nf
  exact Int.ModEq.refl _

theorem gate_margin {a b : Bool} {x y : Cipher} {s : Setup p} (g : Gate)
    (hx : Within (phase s x) (encodeWord a) (1/(d:ℝ)))
    (hy : Within (phase s y) (encodeWord b) (1/(d:ℝ))) :
    Within (phase s (combine g x y)) (g.center a b) ((g.weight:ℝ)/d) := by
  obtain ⟨i, hi, ei⟩ := hx
  obtain ⟨j, hj, ej⟩ := hy
  refine ⟨g.form.left*i + g.form.right*j, ?_, ?_⟩
  · refine (phase_combined s g x y).trans (Int.ModEq.trans
      (((hi.mul_left g.form.left).add (hj.mul_left g.form.right)).add_right _) ?_)
    unfold Gate.center
    ring_nf
    exact Int.ModEq.refl _
  · push_cast
    rw [add_div, mul_div_assoc, mul_div_assoc]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have hl : 0 < |(g.form.left:ℝ)| := by cases g <;> norm_num [Gate.form]
    have hr : 0 < |(g.form.right:ℝ)| := by cases g <;> norm_num [Gate.form]
    have he := add_lt_add (mul_lt_mul_of_pos_left ei hl) (mul_lt_mul_of_pos_left ej hr)
    suffices (|(g.form.left:ℝ)| * (1/(d:ℝ)) + |(g.form.right:ℝ)| * (1/(d:ℝ))) =
        (g.weight:ℝ)/d from he.trans_eq this
    cases g <;> norm_num [Gate.form, Gate.weight] <;> ring

/-- The operands can even be the same ciphertext. The sum of absolute
weights controls the input error without a probabilistic assumption on
the pair. Freshness is required of the evaluation-key errors. -/
theorem restores_gate (lib : Library p) (s : Setup p) (hp : valid p = true)
    (g : Gate) (ok : (Search.Goal.renew g.weight d).check p bits u = true)
    (hl : p.lowBits = 16) (hn : 0 < switched p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (hu : componentBudget p k c ≤ u) (a b : Bool) (x y : Cipher)
    (hx : Within (phase s x) (encodeWord a) (1/(d:ℝ)))
    (hy : Within (phase s y) (encodeWord b) (1/(d:ℝ))) :
    (keyLaw rows).real {z | ¬ Within (phase s (process lib s hp (combine g x y) (words z) positive))
      (encodeWord (g.truth a b)) (1/(d:ℝ))} ≤ 1 / 2^bits :=
  restores lib s hp ok hl hn rows h hc hu (g.window a b) _ (gate_margin g hx hy)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native
