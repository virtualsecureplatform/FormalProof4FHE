import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverFamily

/-! # A single uniform choice of compiler shared across the entire stored view -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity (Candidate)

theorem union {α ι : Type} [Fintype ι] (S : ProbComp α) (B : ι → α → Prop) :
    Pr[fun x ↦ ∃ i, ¬ B i x | S].toReal ≤ ∑ i, (1 - Pr[B i | S].toReal) := by
  classical
  have he (i : ι) : Pr[fun x ↦ ¬ B i x | S].toReal = 1 - Pr[B i | S].toReal := by
    have h := congrArg ENNReal.toReal (probEvent_compl S (B i))
    rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at h
    simp only [probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at h
    linarith
  have hu := probEvent_exists_finset_le_sum Finset.univ S (fun i x ↦ ¬B i x)
  simp only [Finset.mem_univ, true_and] at hu
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ probEvent_ne_top) hu
  rwa [ENNReal.toReal_sum (fun _ _ ↦ probEvent_ne_top), show
    (∑ i, Pr[fun x ↦ ¬B i x | S].toReal) = _ from Finset.sum_congr rfl fun i _ ↦ he i] at h

variable {r : ℕ → ℕ} {I : ℕ → Type} [∀ k, Fintype (I k)]
  (C : ∀ k, I k → Plan k (r k)) (S : ∀ k, Candidate k)

noncomputable def mass (k : ℕ) :=
  ∑ i : I k, rate (native k) (publicSamples k) (C k i) (narrow k) (slack k)

variable [∀ k, Nonempty (I k)] [∀ k, SampleableType (I k)]

def choose (k : ℕ) : LearningWithErrors.Adversary
    (binary (dimension k) (r k + count k) (narrow k)) := fun X ↦ do
  let i ← $ᵗ I k
  test (native k) (publicSamples k) (radiusAt k + slack k) (retries k)
    (observer S k) (C k i) X

noncomputable def gap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (r k + count k) (narrow k)) (choose C S k)

noncomputable def bias (k : ℕ) (i : I k) :=
  signedGap (native k) (publicSamples k) (radiusAt k) (retries k) (slack k)
    (observer S k) (C k i) (narrow k)

theorem average (k : ℕ) :
    (∑ i, bias C S k i) ≤ Fintype.card (I k) * gap C S k := by
  have hp : 0 < (Fintype.card (I k) : ℝ) := by positivity
  rw [mul_comm, ← div_le_iff₀ hp, gap, advantage_eq_boolDistAdvantage]
  apply le_trans _ (le_abs_self _)
  unfold LearningWithErrors.realExperiment LearningWithErrors.randomExperiment choose
  rw [probOutput_bind_bind_swap, probOutput_bind_bind_swap (LearningWithErrors.uniformDistr _),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, ← sub_div, ← Finset.sum_sub_distrib]
  exact le_rfl

theorem finite (k : ℕ) (hk : Ready k) :
    mass C k * (recovery S k / 2) ≤ (Fintype.card (I k):ℝ) *
      (gap C S k + (1/2:ℝ)^k + (overhead (count k) k + overhead (count k) k)) := by
  let R := fun i ↦ rate (native k) (publicSamples k) (C k i) (narrow k) (slack k)
  have h (i : I k) : R i * (recovery S k / 2) ≤ bias C S k i + (1/2:ℝ)^k +
      (overhead (count k) k + overhead (count k) k) := by
    let F : ∀ j, Plan j (r j) := fun j ↦ C j (if h : k = j then h ▸ i else Classical.arbitrary _)
    have ht := signed_finite F S k hk
    have hf : F k = C k i := by simp [F]
    simpa only [joint, signed, hf, R, bias] using ht
  unfold mass
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith only [average C S k]

theorem search_bound (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, (Fintype.card (I k):ℝ) ≤ ((P.eval k:ℕ):ℝ) * mass C k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (gap C S k))) :
    negligible (fun k ↦ ENNReal.ofReal (recovery S k)) := by
  have ht := negligible_ofReal_add (negligible_ofReal_add hc DiscreteGaussianTail.half_pow_negligible)
    (negligible_ofReal_add native_overhead_negligible native_overhead_negligible)
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul ht (2*P))
  filter_upwards [hp, eventually_ready] with k h hk
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ recovery S k :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (I k):ℝ) by positivity)
  refine (mul_le_mul_of_nonneg_right h hn).trans ?_
  convert mul_le_mul_of_nonneg_left (finite C S k hk) (show 0 ≤ 2*((P.eval k:ℕ):ℝ) by positivity)
    using 1 <;> ring

theorem circular (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, (Fintype.card (I k):ℝ) ≤ ((P.eval k:ℕ):ℝ) * mass C k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (gap C (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  of_search D hz fun j ↦ search_bound C (candidate D j) P hp (hc j)

end FormalProof4FHE.LWE.GSWOneCircular.Hint
