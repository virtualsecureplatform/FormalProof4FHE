module

public import FormalProof4FHE.TFHE.PBSExecution

@[expose] public section

/-!
# Integer external products for one conventional rank-one CMUX

A stored polynomial has 1024 coefficients. Its signed extension to integer
indices implements X^1024 = -1. In a TRLWE pair false indexes the mask
and true the body. Rows below are ordered from the least significant
retained digit to the most significant, reversing the C++ array order.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

abbrev Stored := Bool → Index → ℤ
abbrev View := Bool → ℤ → ℤ

def sign (j : ℤ) : ℤ := if j % 2048 < 1024 then 1 else -1

theorem abs_sign (j : ℤ) : |sign j| = 1 := by
  unfold sign
  split <;> norm_num

def extend (p : Stored) : View := fun c j => sign j * p c (position j)

/-- A signed view is completely determined by one block of 1024 words.
The offset k lets us use the same property for negacyclic convolution. -/
def Compatible (x : View) : Prop := ∀ c (j k : ℤ),
  x c (j-k) = sign j * x c ((position j).val-k)

theorem compatible_extend (x : Stored) : Compatible (extend x) := by
  intro c j k
  have hp : position (j-k) = position ((position j).val-k) := by
    apply Fin.ext
    simp only [position]
    omega
  have hs : sign (j-k) = sign j * sign ((position j).val-k) := by
    simp only [position, sign]
    split_ifs <;> omega
  rw [extend, extend, hp, hs, mul_assoc]

theorem negacyclic (p : Stored) (c : Bool) (j : ℤ) :
    extend p c (j+1024) = -extend p c j := by
  have hi : position (j+1024) = position j := by
    apply Fin.ext
    simp only [position]
    omega
  have hs : sign (j+1024) = -sign j := by unfold sign; split_ifs <;> omega
  rw [extend, extend, hi, hs, neg_mul]

def delta (j : ℤ) : ℤ := if position j = 0 then sign j else 0

theorem convolve_delta (f : Index → ℤ) (j : ℤ) :
    (∑ i, f i * delta (j-i.val)) = sign j * f (position j) := by
  have hp (i : Index) : position (j-i.val) = 0 ↔ i = position j := by
    simp only [Fin.ext_iff, position, Fin.val_zero]
    omega
  rw [Finset.sum_eq_single (position j)]
  · have hs : sign (j-(position j).val) = sign j := by
      simp only [position, sign]
      split_ifs <;> omega
    rw [delta, ite_eq_left ((hp _).mpr rfl), hs, mul_comm]
  · intro i _ hi
    rw [delta, ite_eq_right (mt (hp i).mp hi), mul_zero]
  · simp

/-- The contribution of a single retained field to the 32-bit message. -/
def gadget (w l : ℕ) (r : Fin l) : ℤ := 2^(32-l*w) * (2^w)^r.val

def signedDigit (w l : ℕ) (x : ℤ) (r : Fin l) : ℤ :=
  let d := 32 - l*w
  let step := (2:ℤ)^d
  let shifted := (x + step * offset w l + halfStep d) % (2^32)
  digit w (shifted / step / (2^w)^r.val)

theorem signedDigit_le (w l : ℕ) (x : ℤ) (r : Fin l) :
    |(signedDigit w l x r : ℝ)| ≤ halfStep w := digit_le _ _

private theorem halfStep_lt (w : ℕ) : (halfStep w : ℤ) < 2^w := by
  have h : 0 < 2^w := Nat.pow_pos (by decide)
  unfold halfStep
  exact_mod_cast (show 2^w / 2 < 2^w by omega)

private theorem offset_lt (w l : ℕ) : 0 ≤ offset w l ∧ offset w l < ((2:ℤ)^w)^l := by
  induction l with
  | zero => simp [offset]
  | succ l ih =>
    rw [offset, pow_succ']
    have h := halfStep_lt w
    have hm := mul_le_mul_of_nonneg_left (show offset w l + 1 ≤ ((2:ℤ)^w)^l by omega)
      (show 0 ≤ (2:ℤ)^w by positivity)
    rw [mul_add, mul_one] at hm
    exact ⟨add_nonneg (by positivity) (mul_nonneg (by positivity) ih.1), by omega⟩

private theorem offset_digit (w l : ℕ) (r : Fin l) :
    digit w (offset w l / ((2:ℤ)^w)^r.val) = 0 := by
  induction l with
  | zero => exact Fin.elim0 r
  | succ l ih =>
    have hd := halfStep_lt w
    rw [offset]
    refine Fin.cases ?_ (fun i => ?_) r
    · simp only [Fin.val_zero, pow_zero, Int.ediv_one, digit,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hd, sub_self]
    · rw [Fin.val_succ, pow_succ', ← Int.ediv_ediv_of_nonneg (by positivity),
        Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt (by positivity) hd,
        zero_add]
      exact ih i

theorem signedDigit_zero (w l : ℕ) (h : l*w ≤ 32) (r : Fin l) :
    signedDigit w l 0 r = 0 := by
  let d := 32 - l*w
  have hq : (2:ℤ)^d * (2^w)^l = 2^32 := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm w, Nat.sub_add_cancel h]
  have hs := halfStep_lt d
  have ho := offset_lt w l
  have hm := mul_le_mul_of_nonneg_left (show offset w l + 1 ≤ ((2:ℤ)^w)^l by omega)
    (show 0 ≤ (2:ℤ)^d by positivity)
  rw [mul_add, mul_one, hq] at hm
  have hu : (halfStep d:ℤ) + 2^d * offset w l < 2^32 := by omega
  have hv : 0 ≤ (halfStep d:ℤ) + 2^d * offset w l :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) ho.1)
  unfold signedDigit
  dsimp only
  rw [zero_add, add_comm, Int.emod_eq_of_lt hv hu, Int.add_mul_ediv_left _ _ (by positivity),
    Int.ediv_eq_zero_of_lt (by positivity) hs, zero_add, offset_digit]

private theorem reconstruct_sum (w l : ℕ) (x : ℤ) :
    (∑ r : Fin l, digit w (x / (2^w)^r.val) * (2^w)^r.val) = reconstruct w x l := by
  induction l generalizing x with
  | zero => simp [reconstruct]
  | succ l ih =>
    rw [Fin.sum_univ_succ, reconstruct, ← ih]
    simp only [Fin.val_zero, pow_zero, Int.ediv_one, mul_one, Fin.val_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ']
    ring

theorem signedDigit_sum (w l : ℕ) (x : ℤ) :
    (∑ r : Fin l, signedDigit w l x r * gadget w l r) = expandedWord x w l := by
  unfold signedDigit gadget expandedWord
  dsimp only
  rw [← reconstruct_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

def projection (key : Index → ℤ) (x : View) (j : ℤ) : ℤ :=
  x true j - ∑ h, key h * x false (j-h.val)

def shift (x : View) (a : ℤ) : View := fun c j => x c (j-a)

theorem project_shift (key : Index → ℤ) (x : View) (j a : ℤ) :
    projection key (shift x a) j = projection key x (j-a) := by
  unfold projection shift
  rw [sub_right_inj]
  exact Finset.sum_congr rfl fun i _ => by rw [sub_right_comm]

theorem project_add (key : Index → ℤ) (x y : View) (j : ℤ) :
    projection key (x+y) j = projection key x j + projection key y j := by
  simp only [projection, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem project_sub (key : Index → ℤ) (x y : View) (j : ℤ) :
    projection key (x-y) j = projection key x j - projection key y j := by
  simp only [projection, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem project_scale (key : Index → ℤ) (x : View) (s j : ℤ) :
    projection key (fun c k => s * x c k) j = s * projection key x j := by
  unfold projection
  rw [mul_sub, Finset.mul_sum]
  rw [sub_right_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

abbrev Digits (l : ℕ) := Bool → Fin l → Index → ℤ
abbrev Rows (l : ℕ) := Bool → Fin l → View

def decompose (w l : ℕ) (p : Stored) : Digits l :=
  fun b r i => signedDigit w l (p b i) r

def product {l : ℕ} (d : Digits l) (rows : Rows l) : View :=
  fun c j => ∑ b, ∑ r, ∑ i, d b r i * rows b r c (j-i.val)

theorem product_add {l : ℕ} (d : Digits l) (r t : Rows l) :
    product d (r+t) = product d r + product d t := by
  funext c j
  simp only [product, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- A single coefficient of the projected row error. These are the
2*l*1024 summands budgeted for each external product. -/
def rowNoise {l : ℕ} (key : Index → ℤ) (d : Digits l) (rows : Rows l) (j : ℤ) : ℤ :=
  ∑ b, ∑ r, ∑ i, d b r i * projection key (rows b r) (j-i.val)

theorem project_product {l : ℕ} (key : Index → ℤ) (d : Digits l) (rows : Rows l) (j : ℤ) :
    projection key (product d rows) j = rowNoise key d rows j := by
  simp only [projection, product, rowNoise, mul_sub, Finset.sum_sub_distrib]
  refine congrArg (fun z : ℤ => _ - z) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun h _ => by rw [sub_right_comm, mul_left_comm]

/-- The plaintext part of a TRGSW key element occupies the diagonal,
at coefficient zero of the chosen mask or body component. -/
def diagonal (w l : ℕ) (s : ℤ) : Rows l :=
  fun b r c j => if b = c then s * gadget w l r * delta j else 0

def expanded (w l : ℕ) (p : Stored) : Stored :=
  fun b i => expandedWord (p b i) w l

theorem product_diagonal (w l : ℕ) (s : ℤ) (p : Stored) :
    product (decompose w l p) (diagonal w l s) =
      fun c j => s * extend (expanded w l p) c j := by
  funext c j
  unfold product diagonal decompose
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceIte]
    unfold extend expanded
    rw [← signedDigit_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have he := convolve_delta (fun i => signedDigit w l (p c i) r) j
    rw [show s * (sign j * (signedDigit w l (p c (position j)) r * gadget w l r)) =
      (s * gadget w l r) * (sign j * signedDigit w l (p c (position j)) r) by ring, ← he,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro b _ hb
    simp [hb]
  · simp

/-- Fuse the product with the previous accumulator, allowing a separate
error for each coefficient of the numerical backend. The rows encrypting
zero are explicit. The diagonal supplies the encrypted selector. -/
def update (w l : ℕ) (s : ℤ) (old : View) (diff : Stored)
    (zero : Rows l) (backend : View) : View :=
  old + product (decompose w l diff) (zero + diagonal w l s) + backend

theorem project_update (w l : ℕ) (s : ℤ) (old : View) (diff : Stored)
    (zero : Rows l) (backend : View) (key : Index → ℤ) (j : ℤ) :
    projection key (update w l s old diff zero backend) j =
      projection key old j + s * projection key (extend (expanded w l diff)) j +
        rowNoise key (decompose w l diff) zero j + projection key backend j := by
  rw [update, product_add, product_diagonal, project_add, project_add, project_add,
    project_scale, project_product]
  ring

/-- Equality of every signed coefficient on the high torus. -/
def Agrees (x y : View) : Prop := ∀ c j, x c j ≡ y c j [ZMOD 2^32]

theorem sum_modEq {ι : Type*} [Fintype ι] {x y : ι → ℤ} {q : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD q]) : (∑ i, x i) ≡ ∑ i, y i [ZMOD q] := by
  have ht := fun i => Int.modEq_iff_add_fac.mp (h i)
  choose k hk using ht
  apply Int.modEq_iff_add_fac.mpr
  exact ⟨∑ i, k i, by simp_rw [hk]; rw [Finset.sum_add_distrib, Finset.mul_sum]⟩

theorem Agrees.project {x y : View} (h : Agrees x y) (key : Index → ℤ) (j : ℤ) :
    projection key x j ≡ projection key y j [ZMOD 2^32] := by
  apply (h true j).sub
  exact sum_modEq fun i => (h false _).mul_left (key i)

theorem mod_phase {x y : ℤ} (h : x ≡ y [ZMOD 2^32]) :
    SamePhase ((x:ℝ) / 2^32) ((y:ℝ) / 2^32) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp h.symm
  refine ⟨k, ?_⟩
  rw [hk]
  push_cast
  ring

def reduce (x : ℤ) : Fin (2^32) :=
  ⟨(x % (2^32)).toNat, by norm_num; omega⟩

theorem reduce_mod (x : ℤ) : x ≡ ((reduce x).val:ℤ) [ZMOD 2^32] := by
  simp only [reduce, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (2:ℤ)^32 ≠ 0))]
  exact (Int.emod_emod _ _).symm

/-- TFHEpp's coefficient-zero extraction reverses and negates all the
mask coefficients except the constant term. -/
def extractMask (p : Stored) (i : Index) : ℤ :=
  if h : i.val = 0 then p false 0 else -p false ⟨1024-i.val, by omega⟩

theorem extractMask_eq (p : Stored) (i : Index) :
    extend p false (0-i.val) = extractMask p i := by
  by_cases h : i.val = 0
  · simp [extend, h, sign, position, extractMask]
  · have hs : sign (0-i.val) = -1 := by unfold sign; split <;> omega
    have hp : position (0-i.val) = ⟨1024-i.val, by omega⟩ := by
      apply Fin.ext
      simp only [position]
      omega
    rw [extend, hs, hp]
    simp [extractMask, h]

def extracted (key : Index → ℤ) (p : Stored) : Fin (2^32) :=
  reduce (p true 0 - ∑ i, key i * extractMask p i)

theorem extracted_eq (key : Index → ℤ) (p : Stored) :
    SamePhase ((projection key (extend p) 0:ℝ)/2^32) (((extracted key p).val:ℝ)/2^32) := by
  have he : extend p true 0 = p true 0 := by simp [extend, sign, position]
  unfold projection extracted
  simp_rw [he, extractMask_eq]
  simpa only [Int.cast_natCast] using
    mod_phase (reduce_mod (p true 0 - ∑ i, key i * extractMask p i))

theorem encodeWord_eq (b : Bool) : (encodeWord b : ℝ) / 2^32 = encode b := by
  cases b <;> norm_num [encodeWord, encode]

def table (l : LUT) : Stored := fun b i => if b then encodeWord (l i) else 0

theorem initial_eq (l : LUT) (key : Index → ℤ) (body j : ℤ) :
    SamePhase (encode (readBit l (j+body)))
      ((projection key (shift (extend (table l)) (-body)) j:ℝ) / 2^32) := by
  refine ⟨0, ?_⟩
  rw [project_shift]
  simp only [projection, extend, table, ↓reduceIte, Bool.false_eq_true, mul_zero,
    Finset.sum_const_zero, sub_zero, sub_neg_eq_add]
  have he : testVectorBit (j+body) = decide ((j+body) % 2048 < 1024) := by
    unfold testVectorBit
    simp only [decide_eq_decide]
    omega
  rw [readBit, he]
  by_cases h : (j+body) % 2048 < 1024 <;> cases b : l (position (j+body)) <;>
    norm_num [h, b, encode, encodeWord, sign]

end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
