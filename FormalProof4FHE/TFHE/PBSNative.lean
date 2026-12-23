module

public import FormalProof4FHE.TFHE.PBSNativeSwitch

@[expose] public section

/-!
# Conventional bootstrapping with explicit torus words

This refinement uses the 16-bit key switch and address conversion, 32-bit
decomposition, row and accumulator arithmetic, and signed decryption.
The polynomial multiplication library is a parameter so the same word
program can be instantiated with the verified finite-precision transform.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native

noncomputable section

open FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

variable {p : Params}

def Covers (v : LowVector p) (a : AddressData p) : Prop :=
  ∀ k, ((v k).toNat:ℤ) = addressWords a k

variable {v : LowVector p} {a : AddressData p}

theorem correction_eq (hl : p.lowBits = 16) (h : Covers v a) :
    correction (fun i => v (some i)) = a.correction := by
  unfold Covers at h
  simp only [correction, AddressData.correction, AddressData.res, residual_eq, h, addressWords, hl]

theorem shift_congr (x : Stored) {i j : ℤ} (h : i ≡ j [ZMOD 2048]) :
    shift (extend x) i = shift (extend x) j := by
  funext b t
  rw [Int.ModEq] at h
  have hp : position (t-i) = position (t-j) := by
    apply Fin.ext
    simp only [position]
    omega
  have hs : sign (t-i) = sign (t-j) := by unfold sign; split_ifs <;> omega
  rw [shift,shift,extend,extend,hp,hs]

def start (v : LowVector p) (lut : LUT) : Stored :=
  let c := correction fun i => v (some i)
  store (shift (extend (table lut)) (bodyIndex (v none) c).toNat)

theorem start_eq (hl : p.lowBits = 16) (h : Covers v a) (lut : LUT) :
    start v lut = firstAcc lut a := by
  simp only [start, correction_eq hl h, firstAcc, hl]
  rw [shift_congr _ (bodyIndex_mod _ _), h, addressWords]

def fields (idx : LowWord) (old : Stored) (z : Row p) : Poly := fun j =>
  let rot := BitVec.ofInt 32 (extend old z.1 (j.val - (idx.toNat:ℤ)))
  getDigit p.bgBits (rot - BitVec.ofInt 32 (old z.1 j)) z.2.rev

theorem fields_eq (hp : valid p = true) (hl : p.lowBits = 16) (h : Covers v a)
    (i : Fin p.n) (old : Stored) :
    fields (p := p) (maskIndex (v (some i))) old = digits a i old := by
  unfold valid at hp
  obtain ⟨_,_,_,_,_,_,_,_,hlv,_,ht,_⟩ := of_decide_eq_true hp
  have hw : p.bgBits < 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hlv) ht
  funext z j
  unfold Covers at h
  simp only [fields, maskIndex_eq, h, addressWords, ← cast_sub, digits, decompose]
  rw [← Fin.rev_rev z.2, ← getDigit_eq _ hw ht.le]
  simp only [difference, store, Pi.sub_apply, shift, extend_at, hl, cast_mod, Fin.rev_rev]

def bitColumn (sel : ℤ) (rows : KeyBlock p) (b : Bool) (z : Row p) : Poly := fun j =>
  let diag := if z.1 = b ∧ j = 0 then
      BitVec.ofInt 32 sel * (1#32 <<< fieldShift p.bgBits z.2.rev)
    else 0#32
  (BitVec.ofInt 32 (rows z.1 z.2 b j) + diag).toInt

theorem one_shift (n : ℕ) : 1#32 <<< n = BitVec.ofInt 32 (2^n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, Int.toNat_emod, Int.toNat_pow_of_nonneg]

theorem bitColumn_eq (ht : p.levels*p.bgBits ≤ 32) (sel : ℤ) (rows : KeyBlock p) (b : Bool) :
    bitColumn sel rows b = column sel rows b := by
  funext z j
  simp only [bitColumn, one_shift, gadget_eq ht, Fin.rev_rev, column]
  split
  · rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, signed]
  · rw [BitVec.add_zero,add_zero,signed]

variable (lib : Library p) (s : Setup p)

def makeKey (x : Errors p) (i : Fin p.n) : KeyBlock p := fun t r b j =>
  let m := s.ringMask i t r
  let e := x (some (.inr (brNumber (p := p) i t r j)))
  let y := lib.mul s.highKey (fun k => (BitVec.ofInt 32 (m k)).toInt) j
  if b then ((BitVec.ofInt 32 e + BitVec.ofInt 32 y).toNat:ℤ) else m j

theorem makeKey_eq (x : Errors p) (i : Fin p.n) :
    makeKey lib s x i = lib.makeKey s x i := by
  funext t r b j
  simp only [makeKey, Library.makeKey, ← BitVec.ofInt_add, signed, unsigned, Function.comp_def]

def step (key : Bool) (idx : LowWord) (old : Stored) (rows : KeyBlock p) : Stored :=
  if idx.toNat = 0 then fun b j => ((BitVec.ofInt 32 (old b j)).toNat:ℤ) else
    fun b j =>
      let prod := lib.fused (fields idx old) (bitColumn (selector key) rows b) j
      ((BitVec.ofInt 32 (old b j) + BitVec.ofInt 32 prod).toNat:ℤ)

theorem step_eq (hp : valid p = true) (hl : p.lowBits = 16) (h : Covers v a)
    (i : Fin p.n) (old : Stored) (rows : KeyBlock p) :
    step lib (a.key i) (maskIndex (v (some i))) old rows = lib.step a i old rows := by
  have he : skip a i = true ↔ (maskIndex (v (some i))).toNat = 0 := by
    have hm := maskIndex_eq (v (some i))
    rw [h, addressWords] at hm
    simp only [skip, hl, decide_eq_true_eq]
    norm_num
    omega
  simp only [step, Library.step, he, fields_eq hp hl h, bitColumn_eq (valid_precisions hp).2,
    ← BitVec.ofInt_add, unsigned]

/-- Coefficient-zero extraction reverses the nonconstant part of the
mask and changes its sign. The phase is accumulated modulo 2^32. -/
def extract (acc : Stored) (i : Index) : High :=
  if h : i.val = 0 then BitVec.ofInt 32 (acc false 0)
  else -BitVec.ofInt 32 (acc false ⟨1024-i.val, by omega⟩)

theorem extract_eq (acc : Stored) (i : Index) :
    extract acc i = BitVec.ofInt 32 (extractMask acc i) := by
  unfold extract extractMask
  split
  · rfl
  · rw [BitVec.ofInt_neg]

def subtractMask (key : Poly) (acc : Stored) (w : High) (i : Index) : High :=
  w - BitVec.ofInt 32 (key i) * extract acc i

theorem subtractMask_eq (key : Poly) (acc : Stored) (l : List Index) (x : ℤ) :
    l.foldl (subtractMask key acc) (BitVec.ofInt 32 x) =
    BitVec.ofInt 32 (x - (l.map (fun i => key i * extractMask acc i)).sum) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, subtractMask, extract_eq, ← BitVec.ofInt_mul, ← cast_sub,
      ih, List.map_cons, List.sum_cons, sub_add_eq_sub_sub]

def decryptAcc (key : Poly) (acc : Stored) : Bool :=
  let x := (List.finRange 1024).foldl (subtractMask key acc) (BitVec.ofInt 32 (acc true 0))
  decide (0 < x.toInt)

theorem decryptInt (x : ℤ) :
    decide (0 < (BitVec.ofInt 32 x).toInt) = decodeWord (reduce x) := by
  rw [decrypt]
  congr 1

theorem decryptAcc_eq (key : Poly) (acc : Stored) :
    decryptAcc key acc = decodeWord (extracted key acc) := by
  have h := subtractMask_eq key acc (List.finRange 1024) (acc true 0)
  rw [← List.ofFn_eq_map, List.sum_ofFn] at h
  unfold decryptAcc
  rw [h, decryptInt]
  rfl

def accumulator (center : ℤ) (x : Errors p) (lut : LUT) : Stored :=
  let v := switchedWords s center x
  states (start v lut) (fun i old =>
    step lib (s.key i) (maskIndex (v (some i))) old (makeKey lib s x i)) p.n

/-- For arbitrary allowed secrets, masks, error words and multiplication
results the word implementation has the same accumulator as the ring program. -/
theorem accumulator_eq (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (center : ℤ) (x : Errors p) (lut : LUT) :
    accumulator lib s center x lut = lib.accumulator s center x lut := by
  have h : Covers (switchedWords s center x) (s.address center x) :=
    switched_eq s center x hp hl hn
  have hs (i : Fin p.n) (old : Stored) :
      step lib (s.key i) (maskIndex (switchedWords s center x (some i))) old (makeKey lib s x i) =
      lib.step (s.address center x) i old (lib.makeKey s x i) := by
    rw [makeKey_eq]
    exact step_eq lib hp hl h i old _
  simp only [accumulator, Library.accumulator, start_eq hl h, hs]

def execute (center : ℤ) (x : Errors p) (lut : LUT) : Bool :=
  decryptAcc s.highKey (accumulator lib s center x lut)

theorem execute_eq (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (center : ℤ) (x : Errors p) (lut : LUT) :
    execute lib s center x lut = lib.execute s center x lut := by
  rw [execute, accumulator_eq lib s hp hl hn, decryptAcc_eq, Library.execute]

theorem lookup {bits u k c : ℕ} {ε : ℝ} {conv : Conversion}
    (ok : check p bits u = true) (hl : p.lowBits = 16) (hn : 0 < switched p)
    (v : InputLaw p) (h : Accurate lib ε conv) (hc : Caps p ε k c conv)
    (hu : componentBudget p k c ≤ u) {lut : LUT} {center : ℤ} {bit : Bool}
    (hw : Window lut center bit)
    (rows : RowLaws p := .normal p) :
    (samplingLaw p v.measure rows).real {x | execute lib s center (words x) lut ≠ bit} ≤ 1 / 2^bits := by
  have hp := ok
  simp only [check, Bool.and_eq_true] at hp
  simp only [execute_eq lib s hp.1.1.1 hl hn]
  exact lib.withInput s ok v h hc hu hw rows

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native
