module

public import FormalProof4FHE.TFHE.PBSTail
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer rounding errors on a conventional Boolean PBS path

Work with unwrapped representatives, normalized by the appropriate torus
modulus. No probabilistic assumptions on the low bits or the secrets enter
the bounds. The signed path is for one extracted coefficient.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

/-- Input minus the nearest multiple of the step, with ties rounded up. -/
def roundingError (x : ℤ) (discarded : ℕ) : ℤ :=
  (x + halfStep discarded) % (2 ^ discarded : ℕ) - halfStep discarded

theorem roundingError_eq (x : ℤ) (d : ℕ) :
    roundingError x d =
      x - ((x + halfStep d) / (2 ^ d : ℕ)) * (2 ^ d : ℕ) := by
  unfold roundingError
  rw [Int.emod_def]
  ring

theorem roundingError_le (x : ℤ) (d : ℕ) :
    |(roundingError x d : ℝ)| ≤ halfStep d := by
  have h : |roundingError x d| ≤ (halfStep d : ℤ) := by
    have hp : 0 < ((2 ^ d : ℕ) : ℤ) := by positivity
    have hlo := Int.emod_nonneg (x + halfStep d) hp.ne'
    have hhi := Int.emod_lt_of_pos (x + halfStep d) hp
    rw [abs_le]
    unfold roundingError
    unfold halfStep at *
    omega
  exact_mod_cast h

private theorem sum_le_radius {n : ℕ} {f : Fin n → ℝ} {r : ℝ}
    (hf : ∀ i, |f i| ≤ r) : |∑ i, f i| ≤ n * r := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp

private theorem weighted_le (x w : ℤ) (d : ℕ) (hw : |w| ≤ 1) :
    |(w : ℝ) * roundingError x d| ≤ halfStep d := by
  rw [abs_mul]
  have h : |(w : ℝ)| ≤ 1 := by exact_mod_cast hw
  simpa using mul_le_mul h (roundingError_le x d) (abs_nonneg _) zero_le_one

/-- Shared prefix and switched masks can be correlated with each other
and with the body. The signed weights include the secret coefficients. -/
structure SwitchData (p : Params) where
  body : ℤ
  prefixMask : Fin (copied p) → ℤ
  suffix : Fin (switched p) → ℤ
  prefixKey : Fin (copied p) → ℤ
  suffixKey : Fin (switched p) → ℤ
  prefixSmall : ∀ i, |prefixKey i| ≤ 1
  suffixSmall : ∀ i, |suffixKey i| ≤ 1

def switchError {p : Params} (d : SwitchData p) : ℝ :=
  ((∑ i, (d.prefixKey i : ℝ) * roundingError (d.prefixMask i) (32 - p.lowBits)) -
    roundingError d.body (32 - p.lowBits) +
    (∑ i, (d.suffixKey i : ℝ) * roundingError (d.suffix i) (32 - p.ksRows * p.ksBits))) / 2^32

theorem switchError_le {p : Params} (d : SwitchData p) :
    |switchError d| ≤ (switchRadius p : ℝ) := by
  unfold switchError switchRadius
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^32)]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (sum_le_radius fun i => weighted_le _ _ _ (d.prefixSmall i))
      (roundingError_le _ _))) (sum_le_radius fun i => weighted_le _ _ _ (d.suffixSmall i)) |>.trans ?_)
  exact le_of_eq (by ring)

/-- Uncorrected mask residuals and the body of the low-level ciphertext. -/
structure AddressData (p : Params) where
  mask : Fin p.n → ℤ
  key : Fin p.n → Bool
  body : ℤ

def AddressData.res {p : Params} (a : AddressData p) (i : Fin p.n) : ℤ :=
  roundingError (a.mask i) (p.lowBits - 11)

def AddressData.correction {p : Params} (a : AddressData p) : ℤ := ∑ i, a.res i

/-- TFHEpp uses signed integer division in the correction to the body. -/
def modSwitchError {p : Params} (a : AddressData p) : ℝ :=
  ((∑ i, (if a.key i then (1:ℝ) else 0) * a.res i) -
    a.correction.tdiv 2 -
    roundingError (a.body - a.correction.tdiv 2) (p.lowBits - 11)) / 2^p.lowBits

private theorem halfCorrection (c : ℤ) :
    |(c : ℝ) / 2 - c.tdiv 2| ≤ 1/2 := by
  have h := Int.tmod_add_tdiv_mul c 2
  have h' : (c.tmod 2 : ℝ) + (c.tdiv 2 : ℝ) * 2 = c := by exact_mod_cast h
  rw [abs_le]
  rcases Int.tmod_two_eq c with he | he | he <;> rw [he] at h' <;>
    push_cast at h' <;> constructor <;> linarith

/-- A single mask term after centering the binary secret at one half. -/
def AddressData.term {p : Params} (a : AddressData p) (i : Fin p.n) : ℝ :=
  ((if a.key i then (1:ℝ) else 0) - 1/2) * a.res i / 2^p.lowBits

theorem AddressData.term_le {p : Params} (a : AddressData p) (i : Fin p.n) :
    |a.term i| ≤ (halfStep (p.lowBits - 11) : ℝ) / 2 / 2^p.lowBits := by
  unfold term
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^p.lowBits)]
  have h : |(if a.key i then (1:ℝ) else 0) - 1/2| = 1/2 := by
    split <;> norm_num
  rw [h, one_div, inv_mul_eq_div]
  gcongr
  exact roundingError_le _ _

theorem modSwitch_remainder {p : Params} (a : AddressData p) :
    |modSwitchError a - ∑ i, a.term i| ≤
      ((halfStep (p.lowBits - 11) : ℝ) + 1/2) / 2^p.lowBits := by
  have heq : modSwitchError a - ∑ i, a.term i =
      ((a.correction : ℝ)/2 - a.correction.tdiv 2 -
        roundingError (a.body - a.correction.tdiv 2) (p.lowBits - 11)) / 2^p.lowBits := by
    simp only [modSwitchError, AddressData.term, ← Finset.sum_div, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, AddressData.correction]
    push_cast
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^p.lowBits), add_comm]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (halfCorrection _) (roundingError_le _ _))) (by positivity)

theorem modSwitchError_le {p : Params} (a : AddressData p) :
    |modSwitchError a| ≤ (modSwitchRadius p : ℝ) := by
  have h := modSwitch_remainder a
  have hs := sum_le_radius a.term_le
  unfold modSwitchRadius
  push_cast
  calc
    _ ≤ |modSwitchError a - ∑ i, a.term i| + |∑ i, a.term i| := by
      simpa using abs_add_le (modSwitchError a - ∑ i, a.term i) (∑ i, a.term i)
    _ ≤ _ := (add_le_add h hs).trans_eq (by ring)

/-- A componentwise bound for a rank-one backend implies a bound on the
extracted phase. The weights include negacyclic signs and the secret.
With at most one unit per coefficient this gives 1025 units per CMUX. -/
theorem backend_phase_le {ε body : ℝ} {mask : Fin 1024 → ℝ} {key : Fin 1024 → ℤ}
    (hb : |body| ≤ ε) (hm : ∀ j, |mask j| ≤ ε) (hk : ∀ j, |key j| ≤ 1) :
    |body - ∑ j, (key j : ℝ) * mask j| ≤ 1025 * ε := by
  have h (j : Fin 1024) : |(key j : ℝ) * mask j| ≤ ε := by
    rw [abs_mul]
    have h' : |(key j : ℝ)| ≤ 1 := by exact_mod_cast hk j
    simpa using mul_le_mul h' (hm j) (abs_nonneg _) zero_le_one
  refine (abs_sub _ _).trans ((add_le_add hb (sum_le_radius h)).trans_eq ?_)
  push_cast
  ring

/-- One signed output path through a sequence of binary CMUXes. The 1025
terms represent one body residual and 1024 mask residuals multiplied by a
signed secret, allowing zero for skipped steps or an unselected difference.
The backend allowance applies to the whole phase of each step. -/
structure RotationData (p : Params) (fftUnits : ℕ) where
  coeff : Fin p.n → Fin 1025 → ℤ
  weight : Fin p.n → Fin 1025 → ℤ
  small : ∀ i j, |weight i j| ≤ 1
  backend : Fin p.n → ℝ
  backend_bound : ∀ i, |backend i| ≤ fftUnits

def rotationError {p : Params} {u : ℕ} (r : RotationData p u) : ℝ :=
  (∑ i, ((∑ j, (r.weight i j : ℝ) *
    roundingError (r.coeff i j) (32 - p.levels * p.bgBits)) + r.backend i)) / 2^32

def RotationData.term {p : Params} {u : ℕ} (r : RotationData p u)
    (k : Fin p.n × Fin 1025) : ℝ :=
  (r.weight k.1 k.2 : ℝ) *
    roundingError (r.coeff k.1 k.2) (32 - p.levels * p.bgBits) / 2^32

theorem RotationData.term_le {p : Params} {u : ℕ} (r : RotationData p u)
    (k : Fin p.n × Fin 1025) :
    |r.term k| ≤ (halfStep (32 - p.levels * p.bgBits) : ℝ) / 2^32 := by
  rw [term, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^32)]
  exact div_le_div_of_nonneg_right (weighted_le _ _ _ (r.small _ _)) (by positivity)

theorem rotation_remainder {p : Params} {u : ℕ} (r : RotationData p u) :
    |rotationError r - ∑ k, r.term k| ≤ (p.n : ℝ) * u / 2^32 := by
  have heq : rotationError r - ∑ k, r.term k = (∑ i, r.backend i) / 2^32 := by
    simp only [rotationError, Fintype.sum_prod_type, RotationData.term, Finset.sum_add_distrib,
      ← Finset.sum_div]
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^32)]
  exact div_le_div_of_nonneg_right (sum_le_radius r.backend_bound) (by positivity)

theorem rotationError_le {p : Params} {u : ℕ} (r : RotationData p u) :
    |rotationError r| ≤ (outputRadius p u : ℝ) := by
  unfold rotationError outputRadius
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^32)]
  push_cast
  refine div_le_div_of_nonneg_right (sum_le_radius fun i => ?_) (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ?_ (r.backend_bound i))
  simpa using sum_le_radius fun j =>
    weighted_le (r.coeff i j) _ (32 - p.levels * p.bgBits) (r.small i j)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
