module

public import FormalProof4FHE.TFHE.PBSProduct

@[expose] public section

/-!
# Blind rotation from word-level updates

The sampler must describe the weighted errors of the TRGSW encryptions
of zero. All phase transitions, signed residuals and the extracted word
are derived from the coefficientwise CMUX equations modulo 2^32.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

def selector (b : Bool) : ℤ := if b then 1 else 0

/-- The coefficient of the row read by digit i is at position j-i.
For each fixed output path this is a permutation, so no row coefficient
needs to be charged twice in one product. -/
def order (j : ℤ) : Equiv.Perm Index :=
  let f := fun i : Index => position (j-i.val)
  have h : Function.Involutive f := by
    intro i
    apply Fin.ext
    simp only [f, position]
    omega
  ⟨f, f, h, h⟩

theorem project_signed (key : Index → ℤ) (x : Stored) (j : ℤ) :
    projection key (extend x) j =
      sign j * projection key (extend x) (position j).val := by
  have he := compatible_extend x
  have hb := he true j 0
  rw [sub_zero, sub_zero] at hb
  unfold projection
  rw [hb, mul_sub, Finset.mul_sum, sub_right_inj]
  exact Finset.sum_congr rfl fun i _ => by rw [he _ j _, mul_left_comm]

def rowWeight {l : ℕ} (d : Digits l) (b : Bool) (r : Fin l) (j : ℤ) (h : Index) : ℤ :=
  d b r (order j h) * sign (j-(order j h).val)

theorem rowWeight_le (w l : ℕ) (x : Stored) (b : Bool) (r : Fin l) (j : ℤ) (h : Index) :
    |(rowWeight (decompose w l x) b r j h : ℝ)| ≤ halfStep w := by
  have hs : |(sign (j-(order j h).val) : ℝ)| = 1 := by exact_mod_cast abs_sign _
  rw [rowWeight, Int.cast_mul, abs_mul, hs, mul_one]
  exact signedDigit_le _ _ _ _

theorem rowNoise_reindexed {l : ℕ} (key : Index → ℤ) (d : Digits l)
    (raw : Bool → Fin l → Stored) (j : ℤ) :
    rowNoise key d (fun b r => extend (raw b r)) j =
      ∑ b, ∑ r, ∑ h : Index, rowWeight d b r j h * projection key (extend (raw b r)) h.val := by
  unfold rowNoise
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  symm
  apply Fintype.sum_equiv (order j)
  intro h
  have he : position (j-(order j h).val) = h := (order j).symm_apply_apply h
  rw [project_signed _ _ (j-(order j h).val), he, rowWeight, mul_assoc]

/-- Index 0 is the body. The remaining positions correspond to mask
terms in the negacyclic product with the high secret. -/
def gathered (x : Stored) (j : ℤ) : Fin 1025 → ℤ :=
  Fin.cases (x true (position j)) (fun i => x false (position (j-i.val)))

def signs (key : Index → ℤ) (s : Bool) (j : ℤ) : Fin 1025 → ℤ :=
  Fin.cases (-selector s * sign j)
    (fun i => selector s * key i * sign (j-i.val))

theorem signs_le (key : Index → ℤ) (hk : ∀ i, |key i| ≤ 1) (s : Bool) (j : ℤ)
    (h : Fin 1025) : |signs key s j h| ≤ 1 := by
  have hs : |selector s| ≤ 1 := by cases s <;> norm_num [selector]
  cases h using Fin.cases with
  | zero => simpa only [signs, Fin.cases_zero, abs_mul, abs_neg, abs_sign, mul_one] using hs
  | succ i =>
    simp only [signs, Fin.cases_succ, abs_mul, abs_sign, mul_one]
    simpa using mul_le_mul hs (hk i) (abs_nonneg _) zero_le_one

theorem gathered_phase (key : Index → ℤ) (x : Stored) (s : Bool) (j : ℤ) (f : ℤ → ℤ) :
    (∑ h, (signs key s j h : ℝ) * f (gathered x j h) / 2^32) =
      -((selector s : ℝ) * projection key (extend (fun b i => f (x b i))) j / 2^32) := by
  have he : (∑ h, signs key s j h * f (gathered x j h)) =
      -(selector s * projection key (extend (fun b i => f (x b i))) j) := by
    rw [Fin.sum_univ_succ]
    simp only [signs, gathered, Fin.cases_zero, Fin.cases_succ, projection,
      extend, mul_sub, Finset.mul_sum, mul_assoc, neg_mul, neg_sub]
    ring
  rw [← Finset.sum_div, ← neg_div]
  exact congrArg (fun a : ℝ => a / 2^32) (by exact_mod_cast he)

theorem backend_le (key : Index → ℤ) (hk : ∀ i, |key i| ≤ 1) (e : Stored)
    (j : ℤ) (ε : ℝ) (small : ∀ b i, |(e b i:ℝ)| ≤ ε) :
    |(projection key (extend e) j : ℝ)| ≤ 1025 * ε := by
  have h (b : Bool) (k : ℤ) : |(extend e b k : ℝ)| ≤ ε := by
    have hs : |(sign k : ℝ)| = 1 := by exact_mod_cast abs_sign _
    rw [extend, Int.cast_mul, abs_mul, hs, one_mul]
    exact small _ _
  simp only [projection, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  exact backend_phase_le (h _ _) (fun i => h false (j-i.val)) hk

variable {p : Params} {u : ℕ} {a : AddressData p} {noise : ℕ → ℝ} {l : LUT}

/-- A coefficientwise witness. Accumulators, differences, encryptions
of zero and backend perturbations are represented by signed or unsigned
lifts of the words. The remaining stochastic link concerns only the row
errors. The initial test vector and the extracted word are explicit. -/
structure RingSteps (a : AddressData p) (u : ℕ) (l : LUT) where
  key : Index → ℤ
  small : ∀ i, |key i| ≤ 1
  acc : ℕ → Stored
  diff : Fin p.n → Stored
  rows : Fin p.n → Bool → Fin p.levels → Stored
  backend : Fin p.n → Stored
  initial : Agrees (shift (extend (table l))
    (-nearest (a.body - a.correction.tdiv 2) (p.lowBits - 11))) (extend (acc 0))
  difference : ∀ i : Fin p.n,
    Agrees (shift (extend (acc i.val)) (nearest (a.mask i) (p.lowBits - 11)) -
      extend (acc i.val)) (extend (diff i))
  product : ∀ i : Fin p.n,
    Agrees (update p.bgBits p.levels (selector (a.key i)) (extend (acc i.val))
      (diff i) (fun b r => extend (rows i b r)) (extend (backend i)))
      (extend (acc (i.val+1)))
  allowance : ∀ i : Fin p.n,
    |(projection key (extend (backend i)) (a.target (i.val+1)) : ℝ)| ≤ u

structure RingTrace (a : AddressData p) (u : ℕ) (noise : ℕ → ℝ) (l : LUT)
    extends RingSteps a u l where
  zero : noise 0 = 0
  noise_step : ∀ i : Fin p.n,
    let j := a.target (i.val+1)
    let width := 2 * p.levels * 1024
    SamePhase (noise ((i.val+1)*width) - noise (i.val*width))
      ((rowNoise key (decompose p.bgBits p.levels (diff i))
        (fun b r => extend (rows i b r)) j : ℝ) / 2^32)

def RingSteps.data (t : RingSteps a u l) : RotationData p u where
  coeff i := gathered (t.diff i) (a.target (i.val+1))
  weight i := signs t.key (a.key i) (a.target (i.val+1))
  small i := signs_le t.key t.small (a.key i) (a.target (i.val+1))
  backend i := projection t.key (extend (t.backend i)) (a.target (i.val+1))
  backend_bound := t.allowance

def RingSteps.word (t : RingSteps a u l) := extracted t.key (t.acc p.n)

def RingTrace.phase (t : RingTrace a u noise l) (i : ℕ) (j : ℤ) : ℝ :=
  (projection t.key (extend (t.acc i)) j : ℝ) / 2^32

theorem RingTrace.selected (t : RingTrace a u noise l) (i : Fin p.n) :
    let j := a.target (i.val+1)
    SamePhase (t.phase i.val (j-a.shift i)) (t.phase i.val j - t.data.difference i) := by
  intro j
  have h := (t.difference i).project t.key j
  rw [project_sub, project_shift] at h
  have hid : t.data.difference i =
      -((selector (a.key i) : ℝ) * projection t.key (extend (t.diff i)) j / 2^32) :=
    gathered_phase t.key (t.diff i) (a.key i) j id
  have he : projection t.key (extend (t.acc i.val)) (j-a.shift i) ≡
      projection t.key (extend (t.acc i.val)) j +
      selector (a.key i) * projection t.key (extend (t.diff i)) j [ZMOD 2^32] := by
    have ht := (Int.ModEq.refl (projection t.key (extend (t.acc i.val)) j)).add
      (h.mul_left (selector (a.key i)))
    cases hs : a.key i
    · simp [AddressData.shift, selector, hs]
    · simpa [AddressData.shift, selector, hs] using ht
  have hp := mod_phase he
  rw [hid, sub_neg_eq_add]
  rw [Int.cast_add, Int.cast_mul, add_div] at hp
  exact hp

theorem RingTrace.external (t : RingTrace a u noise l) (i : Fin p.n) :
    let j := a.target (i.val+1)
    let width := 2 * p.levels * 1024
    SamePhase (t.phase i.val j - t.data.expanded i +
      (noise ((i.val+1)*width) - noise (i.val*width)) + t.data.backend i / 2^32)
      (t.phase (i.val+1) j) := by
  intro j width
  have hid : t.data.expanded i =
      -((selector (a.key i) : ℝ) *
        projection t.key (extend (expanded p.bgBits p.levels (t.diff i))) j / 2^32) :=
    gathered_phase t.key (t.diff i) (a.key i) j (fun x => expandedWord x p.bgBits p.levels)
  have he := (t.product i).project t.key j
  rw [project_update] at he
  obtain ⟨k, hk⟩ := mod_phase he
  obtain ⟨z, hz⟩ := t.noise_step i
  rw [hid]
  refine ⟨k+z, ?_⟩
  simp only [Int.cast_add, Int.cast_mul, add_div] at hk ⊢
  simp only [j, width] at hk ⊢
  simp only [phase, RingSteps.data]
  linarith only [hk, hz]

def RingTrace.toRotation (t : RingTrace a u noise l) : RotationTrace a t.data noise t.word (readBit l) where
  phase := t.phase
  zero := t.zero
  initial j := (initial_eq l t.key _ j).trans (mod_phase (t.initial.project t.key j))
  difference := t.selected
  product := t.external
  extract := extracted_eq t.key (t.acc p.n)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
