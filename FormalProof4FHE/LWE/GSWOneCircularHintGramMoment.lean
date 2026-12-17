import FormalProof4FHE.LWE.GSWOneCircularHintGramRound
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCertificate
open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment

/-! Fourth moments for a mask-dependent quadratic simulation residual. -/

variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool

def eval (c : ℤ) (v : Fin n → ℤ) (R : Fraction.Tensor n) (s : Cube n) :=
  c + (∑ i, sign s i * v i) + signed s R

def budget (c : ℤ) (v : Fin n → ℤ) (R : Fraction.Tensor n) :=
  c^2 + 3 * (∑ i, v i ^ 2) + 18 * (∑ i, ∑ j, R i j ^ 2)

theorem nonneg (c : ℤ) (v : Fin n → ℤ) (R : Fraction.Tensor n) :
    0 ≤ budget c v R := by unfold budget; positivity

theorem combine (A B : Cube n → ℤ) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∑ s, A s ^ 4 ≤ 2^n * a^2)
    (hB : ∑ s, B s ^ 4 ≤ 2^n * b^2) :
    (∑ s, (A s + B s)^4) + (∑ s, (A s - B s)^4) ≤ 2^(n+1) * (a + 3*b)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s ↦ A s ^ 2) (fun s ↦ B s ^ 2)
  simp only [← pow_mul, show 2*2=4 by decide] at h
  have hp := h.trans (mul_le_mul hA hB (by positivity) (by positivity))
  have hm : ∑ s, A s ^ 2 * B s ^ 2 ≤ 2^n * a * b := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hp.trans_eq (by ring)
  have he : (∑ s, (A s + B s)^4) + (∑ s, (A s - B s)^4) =
      2 * (∑ s, A s ^ 4) + 12 * (∑ s, A s ^ 2 * B s ^ 2) + 2 * (∑ s, B s ^ 4) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [he, pow_succ]
  linarith [show 0 ≤ (2:ℤ)^n * b^2 by positivity]

def tail (R : Fraction.Tensor (n+1)) : Fraction.Tensor n :=
  fun i j ↦ R i.succ j.succ

def cross (R : Fraction.Tensor (n+1)) (i : Fin n) := R 0 i.succ + R i.succ 0

theorem split_budget (c : ℤ) (v : Fin (n+1) → ℤ) (R : Fraction.Tensor (n+1)) :
    budget c (fun i : Fin n ↦ v i.succ) (tail R) +
      3 * budget (v 0) (cross R) 0 ≤ budget c v R := by
  have h : ∑ i, cross R i ^ 2 ≤ 2 * (∑ i : Fin n, R 0 i.succ ^ 2) +
      2 * (∑ i : Fin n, R i.succ 0 ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold cross
    nlinarith [sq_nonneg (R 0 i.succ - R i.succ 0)]
  unfold budget
  rw [Fin.sum_univ_succ (fun i ↦ v i ^ 2),
    Fin.sum_univ_succ (fun i ↦ ∑ j, R i j ^ 2)]
  simp only [Fin.sum_univ_succ (n := n), Finset.sum_add_distrib, tail, Pi.zero_apply,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  linarith [sq_nonneg (R 0 0)]

theorem split_eval (c : ℤ) (v : Fin (n+1) → ℤ) (R : Fraction.Tensor (n+1))
    (hr : R 0 0 = 0) (b : Bool) (s : Cube n) :
    eval c v R (Fin.cons (α := fun _ ↦ Bool) b s) =
      eval c (fun i : Fin n ↦ v i.succ) (tail R) s +
      (if b then 1 else -1) * eval (v 0) (cross R) 0 s := by
  have hs (i : Fin n) :
      sign (Fin.cons (α := fun _ ↦ Bool) b s) i.succ = sign s i := by
    simp [sign, Carry.bit]
  have hz : sign (Fin.cons (α := fun _ ↦ Bool) b s) 0 = if b then 1 else -1 := by
    cases b <;> norm_num [sign, Carry.bit]
  simp only [eval, signed, Fin.sum_univ_succ (n := n), hs, hz, hr, tail, cross,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc, mul_left_comm]
  ring

theorem fourth (c : ℤ) (v : Fin n → ℤ) (R : Fraction.Tensor n) (hr : ∀ i, R i i = 0) :
    ∑ s, eval c v R s ^ 4 ≤ 2^n * budget c v R ^ 2 := by
  induction n generalizing c with
  | zero => simp [eval, signed, budget, ← pow_mul]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ s : Cube n, eval c v R (Fin.cons (α := fun _ ↦ Bool) true s) ^ 4) +
      (∑ s : Cube n, eval c v R (Fin.cons (α := fun _ ↦ Bool) false s) ^ 4) ≤ _
    simp only [split_eval c v R (hr 0), ite_true, Bool.false_eq_true, ite_false, one_mul,
      neg_mul, ← sub_eq_add_neg]
    refine (combine _ _ _ _ (nonneg _ _ _) (nonneg _ _ _)
      (ih c (fun i ↦ v i.succ) (tail R) (fun i ↦ hr i.succ))
      (ih (v 0) (cross R) 0 (fun _ ↦ rfl))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (nonneg _ _ _) (mul_nonneg (by decide) (nonneg _ _ _)))
        (split_budget c v R) 2) (by positivity)

def energy (R : Fraction.Tensor n) := ∑ i, ∑ j, R i j ^ 2

theorem signed_fourth (R : Fraction.Tensor n) (hr : ∀ i, R i i = 0) :
    ∑ s, signed s R ^ 4 ≤ 2^n * (18 * energy R)^2 := by
  simpa [eval, budget, energy] using fourth 0 0 R hr

def safe (R : Fraction.Tensor n) (B : ℕ) :=
  (∀ i, R i i = 0) ∧ 18 * n * energy R ≤ (B:ℤ)^2

theorem rare (R : Fraction.Tensor n) (B : ℕ) (h : safe R B) :
    Pr[fun s ↦ B < (signed s R).natAbs | $ᵗ Cube n] ≤ 1 / (n:ℝ≥0∞)^2 := by
  classical
  let S := Finset.univ.filter fun s ↦ B < (signed s R).natAbs
  have h1 : (S.card:ℤ) * ((B:ℤ)+1)^4 ≤ ∑ s, signed s R ^ 4 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun s hs ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ ↦ by positivity) : ∑ s ∈ S, signed s R ^ 4 ≤ _)
    have ht := (Finset.mem_filter.mp hs).2
    rw [← (show Even (4:ℕ) by decide).pow_abs (signed s R)]
    rw [← Int.natCast_natAbs]
    exact pow_le_pow_left₀ (by positivity) (by omega) _
  have h2 : (S.card:ℤ) * n^2 ≤ 2^n := by
    apply le_of_mul_le_mul_right _ (show 0 < ((B:ℤ)+1)^4 by positivity)
    have he : 0 ≤ energy R := by unfold energy; positivity
    calc
      _ = (S.card * ((B:ℤ)+1)^4) * (n:ℤ)^2 := by ring
      _ ≤ (2^n * (18 * energy R)^2) * (n:ℤ)^2 :=
        mul_le_mul_of_nonneg_right (h1.trans (signed_fourth R h.1)) (by positivity)
      _ = (2:ℤ)^n * (18 * n * energy R)^2 := by ring
      _ ≤ (2:ℤ)^n * (((B:ℤ)+1)^2)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (h.2.trans (by nlinarith [Int.natCast_nonneg B])) _) (by positivity)
      _ = _ := by ring
  rw [probEvent_uniformSample, show Fintype.card (Cube n) = 2^n by simp [Cube]]
  change (S.card:ℝ≥0∞) / ↑(2^n:ℕ) ≤ _
  by_cases hn : n = 0
  · simp [hn]
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm,
    div_eq_mul_inv, one_mul]
  apply (ENNReal.mul_le_mul_iff_left (show (n:ℝ≥0∞)^2 ≠ 0 by positivity) (by finiteness)).mp
  rw [mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), mul_one]
  exact_mod_cast h2

open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product

variable {r : ℕ → ℕ}
abbrev Search (k m : ℕ) := Fraction.Masks k m → Mixed.Witness (dimension k) m × ℕ
variable (H : ∀ k, Search k (r k))

def matrixAt (k : ℕ) (A : Fraction.Masks k (r k)) :=
  Mixed.residual (A,0) (H k A).1 (first k) (second k) (2^levelAt k)

def passesAt (k : ℕ) (A : Fraction.Masks k (r k)) :=
  let D := (H k A).1
  let B := (H k A).2
  let q := modulus k
  let E := narrowPrecision k
  safe (matrixAt H k A) B ∧
    4 * (q * ((∑ t, Fraction.charge (dimension k) E (D.quad.digits t)) +
      Mixed.cost D E)) + B + 4 * (q + dimension k*q) ≤ 4*q*precision k

instance (k : ℕ) : DecidablePred (passesAt H k) := fun A ↦ by
  unfold passesAt safe
  infer_instance

def attempt (k : ℕ) : Algorithm k (r k) := fun X ↦
  output X (H k X.1).1 (matrixAt H k X.1)

theorem good (k : ℕ) (s : Cube (dimension k))
    (Y : BatchTranscript (ZMod (modulus k)) (dimension k) (r k))
    (he : ∀ j, (Carry.error s Y j).natAbs ≤ narrowPrecision k) (hp : passesAt H k Y.1)
    (hb : (H k Y.1).2 ≥ (signed s (matrixAt H k Y.1)).natAbs) :
    ¬Pair.fails (first k) (second k) (attempt H k) (levelAt k) (precision k) (s,Y) := by
  have h := correct_of_signed s Y (H k Y.1).1 (matrixAt H k Y.1) (first k) (second k)
    (2^levelAt k) _ _ (precision k) he rfl hb hp.2
  intro hf
  apply Nat.not_lt_of_ge h
  simpa only [Pair.fails, attempt, Nat.cast_pow, Nat.cast_ofNat] using hf

variable (P : Polynomial ℕ)

def bad (k : ℕ) (A : Fraction.Masks k (trials P k * r k)) (s : Cube (dimension k)) : Prop :=
  if h : (Trial.accepted (passesAt H) k (trials P k) A).Nonempty then
    let b := (Trial.accepted (passesAt H) k (trials P k) A).min' h
    let Y := blocks k (r k) (trials P k) A b
    (H k Y).2 < (signed s (matrixAt H k Y)).natAbs
  else False

theorem independent_bound {q m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
    (F : Matrix (Fin n) (Fin m) (ZMod q) → Cube n → Prop)
    (hp : ∀ A, Pr[F A | $ᵗ Cube n] ≤ 1 / (n:ℝ≥0∞)^2) :
    Pr[fun x ↦ F x.2.1 x.1 | Pair.instanceDraw n m χ] ≤ 1 / (n:ℝ≥0∞)^2 := by
  let T := do
    let A ← $ᵗ Matrix (Fin n) (Fin m) (ZMod q)
    let s ← $ᵗ Cube n
    let e ← ProbComp.sampleIID m χ
    return (s,A,vecMul (GSWSelfKey.binaryEmbed s) A + e)
  have hl : evalDist (Pair.instanceDraw n m χ) =
      evalDist T := by
    unfold Pair.instanceDraw T
    rw [evalDist_bind_bind_swap]
  rw [probEvent_congr' (p := fun x ↦ F x.2.1 x.1)
    (q := fun x ↦ F x.2.1 x.1) (fun _ _ ↦ Iff.rfl) hl]
  apply probEvent_bind_le_of_forall_le
  intro A _
  refine le_trans (b := Pr[F A | $ᵗ Cube n]) ?_ ?_
  · apply probEvent_bind_le_probEvent
    intro s _ hs
    apply probEvent_eq_zero_iff.mpr
    intro t ht
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨e,_,rfl⟩ := ht
    exact hs
  exact hp A

theorem bad_le (k : ℕ) :
    Pr[fun x ↦ bad H P k x.2.1 x.1 |
      Pair.instanceDraw (dimension k) (trials P k * r k) (narrow k)] ≤
        1 / (dimension k:ℝ≥0∞)^2 := by
  apply independent_bound (narrow k) (bad H P k)
  intro A
  unfold bad
  by_cases h : (Trial.accepted (passesAt H) k (trials P k) A).Nonempty
  · simp only [dite_eq_left h]
    let I := Trial.accepted (passesAt H) k (trials P k) A
    exact rare _ _ (show passesAt H k (blocks k (r k) (trials P k) A (I.min' h)) from
      (Finset.mem_filter.mp (I.min'_mem h)).2).1
  · simp only [dite_eq_right h]
    exact (probEvent_eq_zero_iff.mpr (fun _ _ ↦ id)).le.trans bot_le

def solver (k : ℕ) : Algorithm k (trials P k * r k) :=
  Trial.solve (r := r) (passesAt H) (attempt H) P k

theorem error_le (k : ℕ) :
    error (r := fun k ↦ trials P k * r k) (solver H P) k ≤
      Pr[fun A ↦ ¬passesAt H k A | $ᵗ Fraction.Masks k (r k)] ^ trials P k +
        1 / (dimension k:ℝ≥0∞)^2 := by
  unfold error
  rw [← independent]
  refine le_trans ?_ ((probEvent_or_le _ _ _).trans (add_le_add le_rfl (bad_le H P k)))
  apply probEvent_mono
  intro x hx hf
  by_cases hn : (Trial.accepted (passesAt H) k (trials P k) x.2.1).Nonempty
  · right
    let I := Trial.accepted (passesAt H) k (trials P k) x.2.1
    let c := I.min' hn
    let Y := slice (r := r) k (trials P k) x.2 c
    have hc : passesAt H k Y.1 := (Finset.mem_filter.mp (I.min'_mem hn)).2
    have he (j : Fin (r k)) : (Carry.error x.1 Y j).natAbs ≤ narrowPrecision k :=
      Carry.error_bound (rows := fun u ↦ trials P u * r u) k x hx (finProdFinEquiv (c,j))
    have hs : solver H P k x.2 = attempt H k Y := by
      rw [solver, Trial.solve, dite_eq_left hn]
    rw [bad, dite_eq_left hn]
    by_contra hb
    apply good H k x.1 Y he hc (le_of_not_gt hb)
    simpa only [Pair.fails, hs] using hf
  · exact Or.inl fun b hb ↦ hn ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩

noncomputable def rateAt (k : ℕ) :=
  Pr[passesAt H k | $ᵗ Fraction.Masks k (r k)].toReal

theorem threshold
    (hp : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * rateAt H k) :
    ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 *
      (error (r := fun k ↦ trials P k * r k) (solver H P) k).toReal ≤ 2 := by
  filter_upwards [hp] with k hk
  have hd : dimension k ≠ 0 := by have := dimension_ge k; omega
  have hn : (1:ℝ≥0∞) / (dimension k:ℝ≥0∞)^2 ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top probEvent_ne_top, hn⟩)
      (error_le H P k)) (sq_nonneg _)) ?_
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top probEvent_ne_top) hn,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow (dimension k:ℝ≥0∞),
    ENNReal.toReal_natCast, mul_add, mul_one_div_cancel (by positivity : (dimension k:ℝ)^2 ≠ 0)]
  exact (add_le_add_left (retry (passesAt H k) (d := dimension k) hk) 1).trans (by norm_num)

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * rateAt H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials P u * r u) (solver H P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  IntervalCover.circular_of_pair (r := fun k ↦ trials P k * r k) (solver H P) D (threshold H P hp) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment
