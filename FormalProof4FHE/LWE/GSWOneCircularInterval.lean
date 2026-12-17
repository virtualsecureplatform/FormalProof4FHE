import FormalProof4FHE.LWE.GSWOneCircularCarryFamily

/-! # A public sufficient condition for wrap-count interpolation

An integer projection of the helper equations gives a hidden quotient.
If the interval containing the nuisance coordinates and errors is shorter
than the modulus, the quotient is a public function of two unknown bits.
A mixed difference of ±1 then yields the desired product. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n r M : ℕ} [NeZero q] [NeZero M]

structure Projection (n r : ℕ) where
  coeff : Fin r → ℤ
  shift : Fin n → ℤ

variable (X : BatchTranscript (ZMod q) n r) (P : Projection n r)
  (u v : Fin n) (E : ℕ)

def mask (i : Fin n) : ℤ := (∑ j, P.coeff j * lift (X.1 i j)) - q * P.shift i

def body : ℤ := ∑ j, P.coeff j * lift (X.2 j)

def quotient (s : Fin n → Bool) : ℤ :=
  (∑ j, P.coeff j * wraps s X j) - ∑ i, bit s i * P.shift i

def noise (s : Fin n → Bool) : ℤ := ∑ j, P.coeff j * error s X j

theorem equation (s : Fin n → Bool) :
    quotient X P s * q = (∑ i, bit s i * mask X P i) - body X P + noise X P s := by
  unfold quotient mask body noise
  simp only [sub_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  have hw (j : Fin r) : P.coeff j * wraps s X j * q =
      (∑ i, bit s i * (P.coeff j * lift (X.1 i j))) -
        P.coeff j * lift (X.2 j) + P.coeff j * error s X j := by
    rw [mul_assoc, mul_comm (wraps s X j), exact_wraps, numerator, mul_add, mul_sub,
      Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hw, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i ↦ bit s i * (P.coeff j * lift (X.1 i j)))]
  simp only [mul_assoc, mul_comm (P.shift _) (q : ℤ)]
  ring

def tail (i : Fin n) := if i = u ∨ i = v then (0 : ℤ) else mask X P i

def allowance : ℤ := ∑ j, (P.coeff j).natAbs * (E : ℤ)
def upper : ℤ := (∑ i, max (tail X P u v i) 0) + allowance P E
def lower : ℤ := (∑ i, min (tail X P u v i) 0) - allowance P E

def corner (x y : ℤ) : ℤ :=
  (x * mask X P u + y * mask X P v - body X P + upper X P u v E) / q

def mixed : ℤ :=
  corner X P u v E 1 1 - corner X P u v E 1 0 -
  corner X P u v E 0 1 + corner X P u v E 0 0

def Pass : Prop :=
  upper X P u v E - lower X P u v E < q ∧
    (mixed X P u v E = 1 ∨ mixed X P u v E = -1)

instance : Decidable (Pass X P u v E) := by unfold Pass; infer_instance

omit [NeZero q] in
theorem noise_le (s : Fin n → Bool) (he : ∀ j, (error s X j).natAbs ≤ E) :
    (noise X P s).natAbs ≤ allowance P E := by
  unfold noise allowance
  refine le_trans (Int.ofNat_le.mpr (Int.natAbs_sum_le _ _)) ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Int.natAbs_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (he j)) (by positivity)

theorem corner_eq (s : Fin n → Bool) (huv : u ≠ v)
    (he : ∀ j, (error s X j).natAbs ≤ E) (hp : Pass X P u v E) :
    corner X P u v E (bit s u) (bit s v) = quotient X P s := by
  have hs : (∑ i, bit s i * mask X P i) =
      bit s u * mask X P u + bit s v * mask X P v +
        ∑ i, bit s i * tail X P u v i := by
    have hx (i : Fin n) : bit s i * mask X P i =
        (if i = u then bit s u * mask X P u else 0) +
        (if i = v then bit s v * mask X P v else 0) + bit s i * tail X P u v i := by
      by_cases hi : i = u
      · subst i; simp [tail, huv]
      by_cases hj : i = v
      · subst i; simp [tail, Ne.symm huv]
      simp [hi, hj, tail]
    exact (Finset.sum_congr rfl (fun i _ ↦ hx i)).trans (by simp [Finset.sum_add_distrib])
  have hh : (∑ i, bit s i * tail X P u v i) ≤ ∑ i, max (tail X P u v i) 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases hi : s i <;> simp [bit, hi]
  have hl : (∑ i, min (tail X P u v i) 0) ≤ ∑ i, bit s i * tail X P u v i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases hi : s i <;> simp [bit, hi]
  have hn := noise_le X P E s he
  have hwidth := hp.1
  unfold upper lower at hwidth
  unfold corner upper
  rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast NeZero.pos q : (0 : ℤ) < q),
    equation, hs]
  omega


def canonical (M : ℕ) [NeZero M] (z : ℤ) : Fin M :=
  ⟨(z : ZMod M).val, ZMod.val_lt _⟩

@[simp] theorem canonical_cast (z : ℤ) : ((canonical M z).val : ZMod M) = z :=
  ZMod.natCast_zmod_val _

def rule (M : ℕ) [NeZero M] : Rule M n r :=
  let c := corner X P u v E
  let d := mixed X P u v E
  { offset := d * c 0 0
    linear := fun i ↦ d * (P.shift i +
      (if i = u then c 1 0 - c 0 0 else 0) + (if i = v then c 0 1 - c 0 0 else 0))
    coeff := fun j ↦ canonical M (-d * P.coeff j) }

omit [NeZero q] in
theorem interpolation (s : Fin n → Bool) (hp : Pass X P u v E) :
    let c := corner X P u v E
    mixed X P u v E * (c 0 0 + bit s u * (c 1 0 - c 0 0) +
      bit s v * (c 0 1 - c 0 0) - c (bit s u) (bit s v)) +
      bit s u * bit s v = 0 := by
  intro c
  have h : mixed X P u v E ^ 2 = 1 := by rcases hp.2 with h | h <;> rw [h] <;> norm_num
  cases hu : s u <;> cases hv : s v <;> simp [bit, hu, hv, c]
  unfold mixed at *
  linear_combination -h

theorem rule_fits (s : Fin n → Bool) (huv : u ≠ v)
    (he : ∀ j, (error s X j).natAbs ≤ E) (hp : Pass X P u v E) :
    fits s X (rule X P u v E M) u v := by
  let c := corner X P u v E
  let d := mixed X P u v E
  have ha : (rule X P u v E M).offset + (∑ i, bit s i * (rule X P u v E M).linear i) +
      (∑ j, -d * P.coeff j * wraps s X j) + bit s u * bit s v = 0 := by
    have hi := interpolation X P u v E s hp
    dsimp only at hi
    rw [corner_eq X P u v E s huv he hp, quotient] at hi
    have hlin : (∑ i, bit s i * (rule X P u v E M).linear i) =
        d * ((∑ i, bit s i * P.shift i) + bit s u * (c 1 0 - c 0 0) +
          bit s v * (c 0 1 - c 0 0)) := by
      simp only [rule, mul_left_comm (bit s _) (mixed X P u v E), ← Finset.mul_sum]
      simp [mul_add, mul_ite, Finset.sum_add_distrib, d, c]
    rw [hlin, show (rule X P u v E M).offset = d * c 0 0 from rfl]
    simp only [mul_assoc (-d), ← Finset.mul_sum]
    unfold c d
    linear_combination hi
  unfold fits polynomial
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hh := congrArg (fun z : ℤ ↦ (z : ZMod M)) ha
  simpa only [rule, d, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    canonical_cast, Int.cast_zero] using hh

variable {rows : ℕ → ℕ} (search : ∀ k, BatchTranscript (ZMod (modulus k))
  (dimension k) (rows k) → Projection (dimension k) (rows k))

def solve (k : ℕ) : Interpolator k (rows k) :=
  have : NeZero (divisor k) := ⟨by unfold divisor; positivity⟩
  fun x ↦ rule x (search k x) (first k) (second k) (narrowPrecision k) (divisor k)

noncomputable def rejection (k : ℕ) : ENNReal :=
  Pr[fun x ↦ ¬Pass x.2 (search k x.2) (first k) (second k) (narrowPrecision k) |
    Pair.instanceDraw (dimension k) (rows k) (narrow k)]

theorem failure_le (k : ℕ) : failure (solve search) k ≤ rejection search k := by
  have : NeZero (divisor k) := ⟨by unfold divisor; positivity⟩
  apply probEvent_mono
  intro x hx hn hp
  exact hn (rule_fits _ _ _ _ _ x.1 (distinct k) (error_bound k x hx) hp)

theorem circular_of_projection (R : Polynomial ℕ)
    (hr : ∀ᶠ k in Filter.atTop, rows k ≤ R.eval k)
    (hp : negligible (rejection search)) (D : ∀ k, ViewObserver k)
    (hreal : negligible (fun k ↦ ENNReal.ofReal (realCost (algorithm (solve search)) D k)))
    (hzero : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) :=
  circular_of_interpolation (solve search) R hr
    (negligible_of_le (failure_le search) hp) D hreal hzero

end FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval
