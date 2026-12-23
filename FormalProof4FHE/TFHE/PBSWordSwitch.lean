module

public import FormalProof4FHE.TFHE.PBSRingTrace

@[expose] public section

/-!
# Signed switching tables over integer words

The low TLWE body is the entry at none. Each mask is addressed by some i.
A subset switch copies and rounds the shared prefix. A full switch starts
with zero masks. Each remaining input coefficient contributes a signed
sum of table entries, one entry at most per digit.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

abbrev Low (p : Params) := Option (Fin p.n) → ℤ

variable {p : Params}

def lowProjection (key : Fin p.n → Bool) (x : Low p) : ℤ :=
  x none - ∑ i, selector (key i) * x (some i)

def LowAgrees (x y : Low p) : Prop := ∀ i, x i ≡ y i [ZMOD 2^p.lowBits]

theorem LowAgrees.project {x y : Low p} (h : LowAgrees x y) (key : Fin p.n → Bool) :
    lowProjection key x ≡ lowProjection key y [ZMOD 2^p.lowBits] := by
  apply (h none).sub
  exact sum_modEq fun i => (h (some i)).mul_left (selector (key i))

theorem low_phase {x y : ℤ} {b : ℕ} (h : x ≡ y [ZMOD 2^b]) :
    SamePhase ((x:ℝ) / 2^b) ((y:ℝ) / 2^b) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp h.symm
  refine ⟨k, ?_⟩
  rw [hk]
  push_cast
  field_simp

theorem copied_le (p : Params) : copied p ≤ p.n := by
  unfold copied
  split <;> omega

def lowInput (s : SwitchData p) : Low p
  | none => nearest s.body (32-p.lowBits)
  | some i => if hi : i.val < copied p then
      nearest (s.prefixMask ⟨i.val,hi⟩) (32-p.lowBits) else 0

def addressWords (a : AddressData p) : Low p
  | none => a.body
  | some i => a.mask i

def SharesPrefix (s : SwitchData p) (a : AddressData p) : Prop :=
  ∀ i, s.prefixKey i = selector (a.key (Fin.castLE (copied_le p) i))

private theorem copied_sum {s : SwitchData p} {a : AddressData p} (h : SharesPrefix s a) :
    (∑ i, selector (a.key i) * lowInput s (some i)) =
      ∑ i, s.prefixKey i * nearest (s.prefixMask i) (32-p.lowBits) := by
  by_cases hs : p.subset = true
  · have he : copied p = p.n := by simp [copied, hs]
    symm
    apply Fintype.sum_equiv (finCongr he)
    intro i
    have hi : (finCongr he i).val < copied p := i.isLt
    rw [h, lowInput, dite_eq_left hi]
    rfl
  · have he : copied p = 0 := by simp [copied, hs]
    have : IsEmpty (Fin (copied p)) := by rw [he]; infer_instance
    have hi (i : Fin p.n) : ¬i.val < copied p := by omega
    simp [lowInput, hi]

theorem lowInput_phase {s : SwitchData p} {a : AddressData p}
    (hp : p.lowBits ≤ 32) (h : SharesPrefix s a) :
    s.copiedPhase = (lowProjection a.key (lowInput s) : ℝ) / 2^p.lowBits := by
  have he : (2:ℝ)^p.lowBits * 2^(32-p.lowBits) = 2^32 := by
    rw [← pow_add, Nat.add_sub_of_le hp]
  rw [lowProjection, copied_sum h, lowInput]
  unfold SwitchData.copiedPhase rounded
  push_cast
  simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul]
  rw [← he]
  field_simp

def digitSign (d : ℤ) : ℤ := if d < 0 then -1 else if d = 0 then 0 else 1

/-- For a zero digit this index is unused because its multiplier is zero. -/
def slot (d : ℤ) : ℕ := d.natAbs - 1

theorem digitSign_le (d : ℤ) : |digitSign d| ≤ 1 := by
  unfold digitSign
  split_ifs <;> norm_num

theorem digitSign_slot (d : ℤ) : digitSign d * ((slot d:ℤ)+1) = d := by
  unfold slot digitSign
  split_ifs <;> omega

theorem active_slot_lt (w l : ℕ) (x : ℤ) (r : Fin l) (h : signedDigit w l x r ≠ 0) :
    slot (signedDigit w l x r) < halfStep w := by
  have hm : |signedDigit w l x r| ≤ (halfStep w:ℤ) := by
    exact_mod_cast signedDigit_le w l x r
  rw [abs_le] at hm
  unfold slot
  omega

def lowGadget (p : Params) (r : Fin p.ksRows) : ℤ :=
  2^(p.lowBits - p.ksRows*p.ksBits) * (2^p.ksBits)^r.val

def ksDigit (p : Params) (x : ℤ) := signedDigit p.ksBits p.ksRows x

def lowExpanded (p : Params) (x : ℤ) : ℤ :=
  ∑ r, ksDigit p x r * lowGadget p r

theorem lowExpanded_eq (x : ℤ) (hk : p.ksRows*p.ksBits ≤ p.lowBits)
    (hb : p.lowBits ≤ 32) :
    lowExpanded p x * 2^(32-p.lowBits) = expandedWord x p.ksBits p.ksRows := by
  rw [← signedDigit_sum, lowExpanded, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have he : (2:ℤ)^(32-p.ksRows*p.ksBits) =
      2^(p.lowBits-p.ksRows*p.ksBits) * 2^(32-p.lowBits) := by
    rw [← pow_add, show p.lowBits-p.ksRows*p.ksBits + (32-p.lowBits) =
      32-p.ksRows*p.ksBits by omega]
  rw [lowGadget, gadget, he, ksDigit]
  ring

/-- One suffix coordinate has a table for each level, indexed by the
absolute digit minus one. The ciphertext phase includes its own error. -/
abbrev SwitchTable (p : Params) := Fin p.ksRows → ℕ → Low p

def switchUpdate (start : Low p) (x : ℤ) (rows : SwitchTable p) : Low p :=
  fun i => start i - ∑ r, digitSign (ksDigit p x r) * rows r (slot (ksDigit p x r)) i

def switchRowError (key : Fin p.n → Bool) (rows : SwitchTable p)
    (s : ℤ) (r : Fin p.ksRows) (index : ℕ) : ℤ :=
  lowProjection key (rows r index) - s * ((index:ℤ)+1) * lowGadget p r

def signedError (key : Fin p.n → Bool) (rows : SwitchTable p)
    (s x : ℤ) (r : Fin p.ksRows) : ℤ :=
  let d := ksDigit p x r
  (-digitSign d) * switchRowError key rows s r (slot d)

theorem project_switch (key : Fin p.n → Bool) (start : Low p)
    (s x : ℤ) (rows : SwitchTable p) :
    lowProjection key (switchUpdate start x rows) - lowProjection key start =
      -(s * lowExpanded p x) + ∑ r, signedError key rows s x r := by
  have he : lowProjection key (switchUpdate start x rows) - lowProjection key start =
      ∑ r, -digitSign (ksDigit p x r) * lowProjection key (rows r (slot (ksDigit p x r))) := by
    simp only [lowProjection, switchUpdate, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i r => selector (key i) *
      (digitSign (ksDigit p x r) * rows r (slot (ksDigit p x r)) (some i)))]
    simp only [neg_mul, Finset.sum_neg_distrib]
    have hh (i : Fin p.n) (r : Fin p.ksRows) :
        selector (key i) * (digitSign (ksDigit p x r) * rows r (slot (ksDigit p x r)) (some i)) =
        digitSign (ksDigit p x r) * (selector (key i) * rows r (slot (ksDigit p x r)) (some i)) :=
      mul_left_comm _ _ _
    simp_rw [hh]
    ring
  rw [he, lowExpanded, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold signedError switchRowError
  dsimp only
  linear_combination -s * lowGadget p r * digitSign_slot (ksDigit p x r)

/-- The only probabilistic interface needed at the word level is the
error of each signed lookup. Its phase is compared modulo the low word
size, allowing wraps in every ciphertext component. -/
structure LowSteps (s : SwitchData p) (a : AddressData p) where
  shared : SharesPrefix s a
  state : ℕ → Low p
  rows : Fin (switched p) → SwitchTable p
  first : LowAgrees (lowInput s) (state 0)
  step : ∀ i : Fin (switched p),
    LowAgrees (switchUpdate (state i.val) (s.suffix i) (rows i)) (state (i.val+1))
  last : LowAgrees (state (switched p)) (addressWords a)

structure LowTrace (s : SwitchData p) (a : AddressData p) (noise : ℕ → ℝ)
    extends LowSteps s a where
  noise_step : ∀ i : Fin (switched p), ∀ r : Fin p.ksRows,
    let k := i.val*p.ksRows + r.val
    SamePhase (noise (k+1) - noise k)
      ((signedError a.key (rows i) (s.suffixKey i) (s.suffix i) r : ℝ) / 2^p.lowBits)

variable {s : SwitchData p} {a : AddressData p} {noise : ℕ → ℝ}

theorem LowTrace.combine (t : LowTrace s a noise) (i : Fin (switched p)) :
    SamePhase (noise ((i.val+1)*p.ksRows) - noise (i.val*p.ksRows))
      (((∑ r, signedError a.key (t.rows i) (s.suffixKey i) (s.suffix i) r : ℤ) : ℝ)
        / 2^p.lowBits) := by
  have h := sum_same _ _ (t.noise_step i)
  have he := telescope (fun k => noise (i.val*p.ksRows + k)) p.ksRows
  simp only [← Nat.add_assoc, Nat.add_zero] at he
  rw [he, ← Finset.sum_div] at h
  rw [Nat.succ_mul, Int.cast_sum]
  exact h

theorem LowTrace.phaseStep (t : LowTrace s a noise)
    (hk : p.ksRows*p.ksBits ≤ p.lowBits) (hb : p.lowBits ≤ 32) (i : Fin (switched p)) :
    SamePhase (-((s.suffixKey i : ℝ) * expandedWord (s.suffix i) p.ksBits p.ksRows / 2^32) +
      (noise ((i.val+1)*p.ksRows) - noise (i.val*p.ksRows)))
      ((lowProjection a.key (t.state (i.val+1)) : ℝ) / 2^p.lowBits -
        (lowProjection a.key (t.state i.val) : ℝ) / 2^p.lowBits) := by
  have he := ((t.step i).project a.key).sub (Int.ModEq.refl (lowProjection a.key (t.state i.val)))
  rw [project_switch a.key _ (s.suffixKey i)] at he
  have hs : (s.suffixKey i : ℝ) * expandedWord (s.suffix i) p.ksBits p.ksRows / 2^32 =
      (s.suffixKey i : ℝ) * lowExpanded p (s.suffix i) / 2^p.lowBits := by
    have hq : (2:ℝ)^p.lowBits * 2^(32-p.lowBits) = 2^32 := by
      rw [← pow_add, Nat.add_sub_of_le hb]
    rw [← lowExpanded_eq _ hk hb]
    push_cast
    rw [← hq]
    field_simp
  obtain ⟨z, hz⟩ := low_phase he
  obtain ⟨k, hstep⟩ := t.combine i
  refine ⟨z+k, ?_⟩
  rw [hs, hstep, Int.cast_add]
  rw [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_sub, add_div, neg_div, sub_div] at hz
  linarith only [hz]

def LowTrace.toSwitch (t : LowTrace s a noise) (h : valid p = true) :
    SwitchTrace s a noise := by
  unfold valid at h
  obtain ⟨_,_,_,hb,_,_,_,hk,_⟩ := of_decide_eq_true h
  refine {
    state := fun i => (lowProjection a.key (t.state i) : ℝ) / 2^p.lowBits
    first := ?_
    step := t.phaseStep hk hb
    last := ?_
  }
  · rw [lowInput_phase hb t.shared]
    exact low_phase (t.first.project a.key)
  · have he : (lowProjection a.key (addressWords a):ℝ) / 2^p.lowBits = a.phase := by
      simp only [lowProjection, addressWords, selector, AddressData.phase]
      push_cast
      rfl
    rw [← he]
    exact low_phase (t.last.project a.key)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
