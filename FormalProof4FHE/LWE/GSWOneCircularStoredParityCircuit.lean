import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverDecode
import FormalProof4FHE.LWE.GSWOneCircularStoredParityConverse

/-! # Circuit equivalence for one-wayness of the native stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit
open GSWSampling GSWStoredSecurityView Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters Prediction BoundedMoment
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation

abbrev View (k : ℕ) := StoredView (native k) (dimension k) (publicSamples k)
abbrev Guess (k : ℕ) := View k → Fin (dimension k) → Bool

def wires (k : ℕ) := stored (native k) (publicSamples k) (dimension k) (width k)

noncomputable def wins (k : ℕ) (f : Guess k) :=
  success (fresh k) (native k) (publicSamples k) (fun x ↦ pure (f x))

theorem hit {n : ℕ} (P : ProbComp (Fin n → Bool)) (s : Fin n → Bool) :
    Sketch.accept ((fun t ↦ decide (t = s)) <$> P) = Pr[= s | P].toReal := by
  unfold Sketch.accept
  rw [← RandomCheck.indicator, expectation_map, ← RandomCheck.indicator]
  simp

theorem fixing (k b : ℕ) (S : Candidate k) (h : Decodes (wires k) S b) :
    ∃ f : Guess k, (∀ j, Builds (wires k) {fun x ↦ f x j} b) ∧
      success (fresh k) (native k) (publicSamples k) S ≤ wins k f := by
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := h
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ wins k (f j)) hn
  refine ⟨f i,hf i,?_⟩
  have hs (x : View k) (s : Fin (dimension k) → Bool) :
      Pr[= s | S x].toReal = ∑ j, p j *
        Pr[= s | (pure (f j x) : ProbComp (Fin (dimension k) → Bool))].toReal := by
    rw [← hit, he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hit, map_pure]
  calc
    _ = ∑ j, p j * wins k (f j) := by
      unfold wins success expectation
      simp_rw [hs,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ j, p j * wins k (f i) := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hi j hj) (hp j)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

variable (D : ∀ k, ViewObserver k) {P : Polynomial ℕ}

theorem zero_native (hl : Hard dimension) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)) := by
  have ht (k : ℕ) : ∃ f : IntervalCover.Circuit.Input count k → Bool,
      Builds (sources count k) {f} ((zeroBudget P).eval k) ∧ zeroCost D k ≤ expense count k f := by
    rw [zeroBudget_eval]
    exact fixed_test (native k) (publicSamples k) (count k) (D k) (fresh k) (narrow k)
      (show modulus k = 2^width k by unfold modulus width; rfl) (hd k)
  choose f hf hu using ht
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hu k)) (hl (zeroBudget P) f hf)

def Circular : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ k, ViewObserver k), Small O B →
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k)))

def OneWay : Prop :=
  ∀ (B : Polynomial ℕ) (f : ∀ k, Guess k),
    (∀ k j, Builds (wires k) {fun x ↦ f k x j} (B.eval k)) →
    negligible (fun k ↦ ENNReal.ofReal (wins k (f k)))

open IntervalCover.Circuit.Gates.Decode

theorem deterministic_recovery (hd : Small D P) (j : ℕ) :
    ∃ (B : Polynomial ℕ) (f : ∀ k, Guess k),
      (∀ k i, Builds (wires k) {fun x ↦ f k x i} (B.eval k)) ∧
      ∀ k, recovery D j k ≤ wins k (f k) := by
  let B := votePoly j (queryPoly P)
  have h (k : ℕ) : Decodes (wires k) (WeakCompiler.candidate D j k) (B.eval k) := by
    have hc := vote_bound j k (queryPoly P)
    rw [query_eval] at hc
    exact recover_size (predict (cutoff k) (native k) (publicSamples k) (D k))
      Query.basis (reply (native k) (publicSamples k)
        (show modulus k = 2^width k by unfold modulus; rfl) (hd k) (cutoff k)) hc
  choose f hf hu using fun k ↦ fixing k _ _ (h k)
  exact ⟨B,f,hf,hu⟩

theorem circular_of_oneWay (hl : Hard dimension) (hw : OneWay) : Circular := by
  intro B O ho
  refine circular_of_search O (zero_native O hl ho) fun j ↦ ?_
  obtain ⟨Q,f,hf,hu⟩ := deterministic_recovery O ho j
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hu k)) (hw Q f hf)

theorem verification (B : Polynomial ℕ) (f : ∀ k, Guess k)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (B.eval k)) :
    Small (verifier (fun k x ↦ pure (f k x))) (checkPoly B) := by
  let S : ∀ k, Candidate k := fun k x ↦ pure (f k x)
  have hs (k : ℕ) : Decodes (wires k) (S k) (B.eval k) := by
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f k,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ hf k,?_⟩
    intro x K
    simp [S]
  have hv : Small (verifier S) (checkPoly B) := by
    intro k
    rw [check_eval]
    exact validator (native k) (publicSamples k)
      (show modulus k = 2^width k by unfold modulus; rfl) (wideRadius k) (hs k)
  exact hv

theorem oneWay_of_circular (hl : Hard dimension) (hc : Circular) : OneWay := by
  intro B f hf
  let S : ∀ k, Candidate k := fun k x ↦ pure (f k x)
  have hv := verification B f hf
  exact search_of_circular S (zero_native _ hl hv) (hc _ _ hv)

theorem circular_iff_oneWay (hl : Hard dimension) : Circular ↔ OneWay :=
  ⟨oneWay_of_circular hl, circular_of_oneWay hl⟩

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def uniformGap (k : ℕ) :=
  ProbComp.boolDistAdvantage (real (native k) (dimension k) (publicSamples k) (fresh k) >>= D k)
    (ideal (native k) (dimension k) (publicSamples k) >>= D k)

def Pseudorandom : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ k, ViewObserver k), Small O B →
    negligible (fun k ↦ ENNReal.ofReal (uniformGap O k))

theorem uniform_iff_bias :
    negligible (fun k ↦ ENNReal.ofReal (uniformGap D k)) ↔
    negligible (fun k ↦ ENNReal.ofReal (bias D k)) := by
  let x := uniformGap D
  let y := fun k ↦ (dimension k + 1:ℝ) * bias D k
  have he : negligible (fun k ↦ ENNReal.ofReal |x k - y k|) := by
    refine negligible_of_eventuallyLE ?_ native_overhead_negligible
    filter_upwards [Filter.eventually_ge_atTop 7] with k hk
    apply ENNReal.ofReal_le_ofReal
    unfold x uniformGap ProbComp.boolDistAdvantage y bias
    rw [← abs_of_pos (show 0 < (dimension k+1:ℝ) by positivity), ← abs_mul]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    refine (StoredParity.identity (cutoff k) (native k) (publicSamples k) (D k) (wideRadius k)
      (retries k) (r := scale k ^ 2) (by simp [modulus]) (Overlap.room k hk)).trans ?_
    unfold overhead Reduction.loss
    have h : 2 ^ cutoff k ≤ narrowPrecision k + weight k := Nat.le_add_left _ _
    gcongr
  have hx (k : ℕ) : |x k| = x k := abs_of_nonneg (abs_nonneg _)
  have hy (k : ℕ) : |y k| = y k := abs_of_nonneg
    (mul_nonneg (by positivity) (abs_nonneg _))
  have ht := Internal.Shuffle.transfer x y he
  simp only [hx, hy] at ht
  refine ht.trans ?_
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) (by simp))
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb (size + 1))
    intro k
    rw [Polynomial.eval_add, Polynomial.eval_one, size_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]

theorem pseudorandom_of_oneWay (hw : OneWay) : Pseudorandom := by
  intro B O ho
  have hr (j : ℕ) : negligible (fun k ↦ ENNReal.ofReal (recovery O j k)) := by
    obtain ⟨Q,f,hf,hu⟩ := deterministic_recovery O ho j
    exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hu k)) (hw Q f hf)
  apply (uniform_iff_bias O).mpr
  have hy : negligible (fun k ↦ ENNReal.ofReal (bias O k / 2)) := by
    refine Query.decay (d := dimension) (fun k ↦ le_rfl) _ (recovery O)
      (fun _ ↦ div_nonneg (abs_nonneg _) (by norm_num)) ?_ ?_ hr
    · intro p k
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro p k
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact search_bound (cutoff k) (fresh k) (native k) (publicSamples k) (O k) (Query.depth p k)
  refine negligible_of_le ?_ (negligible_ofReal_add hy hy)
  intro k
  apply ENNReal.ofReal_le_ofReal
  linarith

theorem oneWay_of_pseudorandom (hp : Pseudorandom) : OneWay := by
  intro B f hf
  let S : ∀ k, Candidate k := fun k x ↦ pure (f k x)
  have hv := verification B f hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hp _ (verifier S) hv)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  apply ENNReal.ofReal_le_ofReal
  refine (real_le (fresh k) (native k) (publicSamples k) (wideRadius k) (S k)
    (fresh_bound k)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl ((false_positive (native k) (publicSamples k)
    (wideRadius k) (S k)).trans (margin k hk)))
  unfold uniformGap ProbComp.boolDistAdvantage
  exact sub_le_iff_le_add.mp (le_abs_self _)

/-- No hardness premise. The uniform experiment stores a completely uniform batch. -/
theorem pseudorandom_iff_oneWay : Pseudorandom ↔ OneWay :=
  ⟨oneWay_of_pseudorandom, pseudorandom_of_oneWay⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit
