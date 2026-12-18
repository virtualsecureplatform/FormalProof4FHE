module

public import FormalProof4FHE.TFHE.PBSRun

@[expose] public section

/-!
# Constructing a Boolean PBS from masks, secrets and error words

The masks and secrets can be fixed arbitrarily before sampling the errors.
A numerical backend may perturb the current CMUX as a function of the
current ciphertext and key rows. It has no access to future draws.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

theorem Compatible.shifted {x : View} (h : Compatible x) (a : ℤ) : Compatible (shift x a) := by
  intro c j k
  simp only [shift, sub_sub]
  exact h _ _ _

theorem Compatible.sub {x y : View} (hx : Compatible x) (hy : Compatible y) :
    Compatible (x-y) := by
  intro c j k
  simp only [Pi.sub_apply, hx c j k, hy c j k, mul_sub]

theorem Compatible.add {x y : View} (hx : Compatible x) (hy : Compatible y) :
    Compatible (x+y) := by
  intro c j k
  simp only [Pi.add_apply, hx c j k, hy c j k, mul_add]

theorem compatible_product {l : ℕ} (d : Digits l) (rows : Bool → Fin l → Stored) :
    Compatible (product d (fun b r => extend (rows b r))) := by
  intro c j k
  simp only [product, Finset.mul_sum, sub_sub]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [compatible_extend _ c j, mul_left_comm]

theorem compatible_update (w l : ℕ) (s : ℤ) (old diff : Stored)
    (zero : Bool → Fin l → Stored) (backend : Stored) :
    Compatible (update w l s (extend old) diff (fun b r => extend (zero b r)) (extend backend)) := by
  rw [update, product_add, product_diagonal]
  refine ((compatible_extend old).add ((compatible_product _ _).add ?_)).add
    (compatible_extend backend)
  intro c j k
  dsimp only
  rw [compatible_extend _ c j, mul_left_comm]

/-- Keep the least significant 32 bits of each component. -/
def store (x : View) : Stored := fun b i => x b i.val % 2^32

theorem Compatible.store {x : View} (h : Compatible x) : Agrees x (extend (store x)) := by
  intro c j
  have e := h c j 0
  rw [sub_zero, sub_zero] at e
  conv_lhs => rw [e]
  have hm : x c (position j).val ≡ x c (position j).val % 2^32 [ZMOD 2^32] :=
    (Int.emod_emod _ _).symm
  exact hm.mul_left (sign j)

theorem extend_at (x : Stored) (c : Bool) (i : Index) : extend x c i.val = x c i := by
  have hs : sign (i.val : ℤ) = 1 := by unfold sign; split <;> omega
  have hp : position (i.val : ℤ) = i := by apply Fin.ext; simp only [position]; omega
  rw [extend, hs, one_mul, hp]

def encryptZero (key mask error : Index → ℤ) : Stored :=
  fun b i => if b then
    (error i + ∑ h, key h * extend (fun _ => mask) false (i.val-(h.val:ℤ))) % 2^32
    else mask i

theorem encryptZero_phase (key mask error : Index → ℤ) (i : Index) :
    error i ≡ projection key (extend (encryptZero key mask error)) i.val [ZMOD 2^32] := by
  let a := ∑ h, key h * extend (fun _ => mask) false (i.val-(h.val:ℤ))
  have he : error i + a ≡ (error i + a) % 2^32 [ZMOD 2^32] := (Int.emod_emod _ _).symm
  rw [projection, extend_at]
  have hs := he.sub (Int.ModEq.refl a)
  rw [add_sub_cancel_right] at hs
  exact hs

def states {n : ℕ} {α : Type*} (start : α) (step : Fin n → α → α) : ℕ → α
  | 0 => start
  | i+1 => if h : i < n then step ⟨i,h⟩ (states start step i) else states start step i

private theorem states_step {n : ℕ} {α : Type*} (start : α) (step : Fin n → α → α) (i : Fin n) :
    states start step (i.val+1) = step i (states start step i.val) := by
  rw [states, dite_eq_left i.isLt]

variable {p : Params}

theorem selector_le (b : Bool) : |selector b| ≤ 1 := by cases b <;> norm_num [selector]

/-- Keep one random coordinate for the input, each possible switching
lookup and each coefficient of each bootstrapping encryption of zero. -/
abbrev Slot (p : Params) :=
  Option ((Fin (ksTerms p) × Fin (halfStep p.ksBits)) ⊕ Fin (brTerms p))

abbrev Errors (p : Params) := Slot p → ℤ

def ksNumber (i : Fin (switched p)) (r : Fin p.ksRows) : Fin (ksTerms p) :=
  finProdFinEquiv (i,r)

theorem ksNumber_val (i : Fin (switched p)) (r : Fin p.ksRows) :
    (ksNumber (p := p) i r).val = i.val*p.ksRows + r.val := by
  change r.val + p.ksRows*i.val = _
  rw [Nat.mul_comm, Nat.add_comm]

noncomputable def brNumber (i : Fin p.n) (b : Bool) (r : Fin p.levels) (h : Index) :
    Fin (brTerms p) :=
  finProdFinEquiv (i, enumerate p (b,r,h))

theorem brNumber_val (i : Fin p.n) (b : Bool) (r : Fin p.levels) (h : Index) :
    (brNumber (p := p) i b r h).val = brIndex i b r h := by
  change (enumerate p (b,r,h)).val + width p * i.val = _
  rw [brIndex, Nat.mul_comm, Nat.add_comm]

/-- The subset prefix is shared by construction. All remaining key
coefficients, input masks and evaluation-key masks are fixed before
sampling the errors. There is no distributional restriction on them. -/
structure Setup (p : Params) where
  key : Fin p.n → Bool
  suffixKey : Fin (switched p) → ℤ
  small : ∀ i, |suffixKey i| ≤ 1
  prefixMask : Fin (copied p) → ℤ
  suffixMask : Fin (switched p) → ℤ
  switchMask : Fin (switched p) → Fin p.ksRows → ℕ → Fin p.n → ℤ
  ringMask : Fin p.n → Bool → Fin p.levels → Index → ℤ

namespace Setup

variable (s : Setup p)

def prefixKey (i : Fin (copied p)) := selector (s.key (Fin.castLE (copied_le p) i))

def highKey (i : Index) : ℤ :=
  if h : i.val < copied p then s.prefixKey ⟨i.val,h⟩
  else s.suffixKey ⟨i.val-copied p, by unfold switched; omega⟩

theorem highSmall (i : Index) : |s.highKey i| ≤ 1 := by
  unfold highKey
  split
  · exact selector_le _
  · exact s.small _

def input (center : ℤ) (x : Errors p) : SwitchData p where
  body := (center + x none +
    (∑ i, s.suffixKey i * s.suffixMask i) + (∑ i, s.prefixKey i * s.prefixMask i)) % 2^32
  prefixMask := s.prefixMask
  suffix := s.suffixMask
  prefixKey := s.prefixKey
  suffixKey := s.suffixKey
  prefixSmall _ := selector_le _
  suffixSmall := s.small

theorem encrypted (center : ℤ) (x : Errors p) (z : ℝ) (h : sampleWord 32 z = x none) :
    Encrypted (s.input center x) center z := by
  unfold Encrypted
  rw [h]
  let a := ∑ i, s.prefixKey i * s.prefixMask i
  let b := ∑ i, s.suffixKey i * s.suffixMask i
  let m := center + x none
  have he : m+b+a ≡ (m+b+a)%2^32 [ZMOD 2^32] := (Int.emod_emod _ _).symm
  have ht := (he.sub (Int.ModEq.refl a)).sub (Int.ModEq.refl b)
  rw [add_sub_cancel_right, add_sub_cancel_right] at ht
  exact ht

def rows (x : Errors p) (i : Fin (switched p)) : SwitchTable p :=
  fun r j a => match a with
  | some k => s.switchMask i r j k
  | none =>
    let err := if h : j < halfStep p.ksBits then x (some (.inl (ksNumber i r, ⟨j,h⟩))) else 0
    (err + s.suffixKey i * ((j:ℤ)+1) * lowGadget p r +
      ∑ k, selector (s.key k) * s.switchMask i r j k) % 2^p.lowBits

theorem row_phase (x : Errors p) (i : Fin (switched p)) (r : Fin p.ksRows)
    (j : Fin (halfStep p.ksBits)) :
    x (some (.inl (ksNumber i r,j))) ≡
      switchRowError s.key (s.rows x i) (s.suffixKey i) r j.val [ZMOD 2^p.lowBits] := by
  let a := ∑ k, selector (s.key k) * s.switchMask i r j.val k
  let b := s.suffixKey i * ((j.val:ℤ)+1) * lowGadget p r
  let e := x (some (.inl (ksNumber i r,j)))
  have he : e+b+a ≡ (e+b+a)%2^p.lowBits [ZMOD 2^p.lowBits] := (Int.emod_emod _ _).symm
  have ht := (he.sub (Int.ModEq.refl a)).sub (Int.ModEq.refl b)
  rw [add_sub_cancel_right, add_sub_cancel_right] at ht
  simp only [switchRowError, lowProjection, rows, dite_eq_left j.isLt]
  exact ht

def switchedState (center : ℤ) (x : Errors p) : ℕ → Low p :=
  states (lowInput (s.input center x)) (fun i a k =>
    switchUpdate a (s.suffixMask i) (s.rows x i) k % 2^p.lowBits)

def address (center : ℤ) (x : Errors p) : AddressData p where
  mask k := s.switchedState center x (switched p) (some k)
  body := s.switchedState center x (switched p) none
  key := s.key

def low (center : ℤ) (x : Errors p) : LowSteps (s.input center x) (s.address center x) where
  state := s.switchedState center x
  rows := s.rows x
  shared _ := rfl
  first _ := Int.ModEq.refl _
  step i k := by
    unfold switchedState
    rw [states_step]
    exact (Int.emod_emod _ _).symm
  last k := by cases k <;> exact Int.ModEq.refl _

end Setup

abbrev KeyBlock (p : Params) := Bool → Fin p.levels → Stored

/-- A backend perturbation, relative to exact arithmetic. Its arguments
are the CMUX index, low ciphertext with key, old accumulator, and the
current block of encryptions of zero. -/
abbrev Backend (p : Params) := Fin p.n → AddressData p → Stored → KeyBlock p → Stored

def Bounded (s : Setup p) (f : Backend p) (u : ℕ) : Prop :=
  ∀ i a acc rows j, |(projection s.highKey (extend (f i a acc rows)) j : ℝ)| ≤ u

theorem Bounded.ofComponent {s : Setup p} {f : Backend p} {u : ℕ} {ε : ℝ}
    (h : ∀ i a acc rows b j, |(f i a acc rows b j : ℝ)| ≤ ε)
    (hu : 1025 * ε ≤ u) : Bounded s f u := by
  intro i a acc rows j
  exact (backend_le s.highKey s.highSmall _ j ε (h i a acc rows)).trans hu

theorem exactBounded (s : Setup p) (u : ℕ) : Bounded s 0 u :=
  Bounded.ofComponent (ε := 0) (by intros; simp) (by simp)

noncomputable section

def firstAcc (lut : LUT) (a : AddressData p) : Stored :=
  store (shift (extend (table lut)) (-nearest (a.body - a.correction.tdiv 2) (p.lowBits - 11)))

def difference (a : AddressData p) (i : Fin p.n) (old : Stored) : Stored :=
  store (shift (extend old) (nearest (a.mask i) (p.lowBits - 11)) - extend old)

/-- The 16-bit path promotes the mask to an integer during rounding. A
32-bit addition wraps before shifting, so the last carry also gives zero. -/
def skip (a : AddressData p) (i : Fin p.n) : Bool :=
  let j := nearest (a.mask i) (p.lowBits - 11)
  decide (j = 0 ∨ p.lowBits = 32 ∧ j % 2048 = 0)

theorem difference_skip (a : AddressData p) (i : Fin p.n) (old : Stored)
    (h : skip a i = true) : difference a i old = 0 := by
  let x := nearest (a.mask i) (p.lowBits - 11)
  have hx : x % 2048 = 0 := by
    change decide (x = 0 ∨ p.lowBits = 32 ∧ x % 2048 = 0) = true at h
    rcases of_decide_eq_true h with h | h
    · simp [h]
    · exact h.2
  have he : shift (extend old) x = extend old := by
    funext c j
    have hp : position (j-x) = position j := by
      apply Fin.ext
      simp only [position]
      omega
    have hs : sign (j-x) = sign j := by unfold sign; split_ifs <;> omega
    rw [shift, extend, hp, hs, extend]
  rw [difference, he, sub_self]
  funext b j
  simp [store]

def cmuxStep (f : Backend p) (a : AddressData p) (i : Fin p.n)
    (old : Stored) (rows : KeyBlock p) : Stored :=
  store (update p.bgBits p.levels (selector (a.key i)) (extend old)
    (difference a i old) (fun b r => extend (rows b r)) (extend (f i a old rows)))

/-- A skipped call gives the same words as a zero-perturbation step.
In particular the backend need not even be evaluated in this branch. -/
theorem cmuxStep_skip (hp : p.levels*p.bgBits ≤ 32) (f : Backend p)
    (a : AddressData p) (i : Fin p.n) (old : Stored) (rows : KeyBlock p)
    (h : skip a i = true) (hz : f i a old rows = 0) :
    cmuxStep f a i old rows = fun b j => old b j % 2^32 := by
  funext b j
  rw [cmuxStep, difference_skip _ _ _ h, hz]
  simp only [store, update, Pi.add_apply, extend_at, Pi.zero_apply, product, decompose,
    signedDigit_zero _ _ hp, zero_mul, Finset.sum_const_zero, add_zero]

namespace Setup

variable (s : Setup p) (f : Backend p) (center : ℤ) (x : Errors p)

def block (i : Fin p.n) : KeyBlock p := fun b r =>
  encryptZero s.highKey (s.ringMask i b r)
    (fun h => x (some (.inr (brNumber (p := p) i b r h))))

variable (lut : LUT)

def acc : ℕ → Stored :=
  states (firstAcc lut (s.address center x))
    (fun i old => cmuxStep f (s.address center x) i old (s.block x i))

theorem acc_step (i : Fin p.n) :
    s.acc f center x lut (i.val+1) =
      cmuxStep f (s.address center x) i (s.acc f center x lut i.val) (s.block x i) :=
  states_step _ _ i

def diff (i : Fin p.n) := difference (s.address center x) i (s.acc f center x lut i.val)

def rotation {u : ℕ} (hu : Bounded s f u) : RingSteps (s.address center x) u lut where
  key := s.highKey
  small := s.highSmall
  acc := s.acc f center x lut
  diff := s.diff f center x lut
  rows := s.block x
  backend i := f i (s.address center x) (s.acc f center x lut i.val) (s.block x i)
  initial := ((compatible_extend (table lut)).shifted _).store
  difference i := (((compatible_extend _).shifted _).sub (compatible_extend _)).store
  product i := by
    rw [s.acc_step]
    exact (compatible_update _ _ _ _ _ _ _).store
  allowance i := hu i _ _ _ _

/-- Decrypt coefficient zero after performing the low switch and every CMUX. -/
def evaluate : Bool := decodeWord (extracted s.highKey (s.acc f center x lut p.n))

def result (bit : Bool) (x : Errors p) : Bool := s.evaluate f (encodeWord bit) x positive

end Setup
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
