import FormalProof4FHE.LWE.GSWOneCircularTangentFairPool

/-! # A combined full-dimensional test with two calls and bounded randomness -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
open BoundedUniform Recycle Restriction Prediction Extrapolate
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWQuadraticPreimage

section Uses
open Calls
variable {V α : Type} {b : ℕ}

theorem choice_uses {F G : Obs V → ProbComp Bool} (hf : Uses b F) (hg : Uses b G) :
    Uses b (fun D ↦ Fair.choice (F D) (G D)) := by
  unfold Fair.choice
  refine Calls.sample _ _ ?_
  intro s
  cases s
  · have h := Calls.bind (m := 0) G (fun _ b ↦ pure (!b)) hg (fun _ ↦ free _)
    rw [Nat.zero_add] at h
    simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def]
    exact h
  exact hf

theorem compare_uses (U : ProbComp α) (T : Obs V → α → ProbComp Bool)
    (ht : ∀ x, Uses 1 (fun D ↦ T D x)) (x y : α) :
    Uses 2 (fun D ↦ Fair.compare U (T D) x y) := by
  have hi (z : α) : Uses 2 (fun D ↦ inner U (T D) x z) :=
    choice_uses (gated T ht _ z) (gated T ht _ z)
  exact choice_uses (hi y) (Calls.sample U _ hi)

end Uses

variable (c k : ℕ)
local notation "N" => Nat.choose (dimension k) 2
local notation "M" => count k
local notation "Q" => modulus k
local notation "d" => dimension k
local notation "p" => Path.Initial.length c k
local notation "Raw" j:arg => BatchTranscript (ZMod Q) d j
local notation "S" j:arg => LearningWithErrors.distr (binary d j (narrow k))
local notation "U" j:arg => LearningWithErrors.uniformDistr (binary d j (narrow k))

def challenge (D : ViewObserver k) :=
  combine (check k M (fun x ↦ zeroInput k x >>= D)) (pooled p k D)

theorem calls (X : Raw (M+M+(N+N))) :
    Calls.Uses 2 (fun D ↦ challenge c k D X) := by
  unfold challenge combine
  refine Calls.sample _ _ fun i ↦ ?_
  let Y := splitEquiv (ZMod Q) d (M+M) (N+N) X
  fin_cases i
  · let Z := splitEquiv (ZMod Q) d M M Y.1
    exact compare_uses (uniformBatch k M) (fun D : ViewObserver k ↦ fun x ↦ zeroInput k x >>= D)
      (fun x ↦ Calls.sample (zeroInput k x) _ Calls.once) Z.1 Z.2
  · let Z := splitEquiv (ZMod Q) d N N Y.2
    change Calls.Uses 2 (fun D ↦ pooled p k D Y.2)
    unfold pooled
    refine Calls.sample _ _ fun j ↦ ?_
    exact compare_uses (uniformBatch k N) (fun D : ViewObserver k ↦
      Twin.translate (cutoff k) (fun x ↦ realInput k x >>= D) (offset p j))
      (fun _ ↦ Calls.sample _ _ Calls.once) Z.1 Z.2

def idealTest (D : ViewObserver k) :=
  combine (Twin.check (Calls.zeroTest k D))
    (Twin.test (cutoff k) (Calls.compiled k D) (offset p))

theorem law (D : ViewObserver k) (X : Raw (M+M+(N+N))) :
    evalDist (challenge c k D X) = evalDist (idealTest c k D X) := by
  unfold challenge idealTest combine
  refine evalDist_bind_congr' _ fun i ↦ ?_
  let Y := splitEquiv (ZMod Q) d (M+M) (N+N) X
  fin_cases i
  · exact check_law k M _ _ (zero_law k D) Y.1
  · exact pooled_law p k D Y.2

noncomputable def overhead := 1 + (tapeBits p k + bits (rawBits k M + rawBits k N) (budget.eval k))

theorem bound {t : ℕ} (D : ViewObserver k) (hd : ∀ v, CoinBound (D v) t)
    (X : Raw (M+M+(N+N))) :
    CoinBound (challenge c k D X) (overhead c k + 2*t) := by
  unfold overhead
  rw [add_assoc 1]
  refine combine_bound _ _ ?_ ?_ _
  · intro x
    have he := check_bound k M (fun y ↦ zeroInput k y >>= D)
      (fun y ↦ coinBound_bind (zero_bound k y) hd) x
    exact he.mono (by unfold bits; omega)
  · intro x
    exact (pooled_bound p k D hd x).mono (by unfold bits; omega)

noncomputable def polynomial : Polynomial ℕ :=
  let t := Polynomial.X+1
  let n := 2*t^5
  let R := fun m ↦ n * (m * t^2) + m * t^2
  1 + (n + (n + n*t^2) + (1 + ((R rowPolynomial + R (n^2)) +
    (1 + (((R rowPolynomial + R (n^2)) + budget) + budget)))))

theorem polynomial_bound : overhead c k ≤ polynomial.eval k := by
  have hn : d = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have he : polynomial.eval k = 1 + (d + (d+d*scale k^2) +
      bits (rawBits k M + rawBits k (d^2)) (budget.eval k)) := by
    simp only [polynomial, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, rowPolynomial_eval]
    unfold bits rawBits count
    simp only [hn, scale]
  have hp : p+1 ≤ d := by have := Path.Initial.size c k; omega
  have ht : ticketWidth (p+1) ≤ d :=
    ticketWidth_le (by omega) (hp.trans_lt (Nat.lt_two_pow_self))
  have hc : N ≤ d^2 := Nat.choose_le_pow _ _
  rw [he]
  unfold overhead tapeBits bits rawBits
  rw [mul_one]
  gcongr
  omega

theorem unit {α : Type} (A B : ProbComp α) (T : α → ProbComp Bool) :
    |delta A B T| ≤ 1 := by
  have h (P : ProbComp α) : score P T ≤ 1 := by
    simpa only [score, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (show Pr[= true | P >>= T] ≤ 1 from probOutput_le_one)
  have hn (P : ProbComp α) : 0 ≤ score P T := ENNReal.toReal_nonneg
  rw [delta, abs_le]
  constructor <;> linarith [h A, h B, hn A, hn B]

variable (D : ∀ j, ViewObserver j)

noncomputable def expense :=
  LearningWithErrors.realAdvantage (binary d (M+M+(N+N)) (narrow k)) (challenge c k (D k))

theorem transfer : Path.Initial.expense c D k ≤ 2 * expense c k D := by
  let A := Calls.zeroTest k (D k)
  let B := Twin.test (cutoff k) (Calls.compiled k (D k)) (offset p)
  let z := delta (S (M+M)) (U (M+M)) (Twin.check A)
  let y := delta (S (N+N)) (U (N+N)) B
  have hz : (zeroCost D k)^2 ≤ 4*z := centered (narrow k) A
  have hn : 0 ≤ z := by linarith [sq_nonneg (zeroCost D k)]
  have hy : 0 ≤ y := positive (narrow k) (cutoff k) (Calls.compiled k (D k)) (offset p)
  have hp : Path.Initial.pairCost c D k ≤ 2*y := by
    have h := dominated p (narrow k) (cutoff k) (Calls.compiled k (D k))
    rw [advantage_eq_boolDistAdvantage] at h
    change Path.Initial.pairCost c D k ≤ 2 * |y| at h
    rwa [abs_of_nonneg hy] at h
  have he : 2 * expense c k D = z+y := by
    rw [expense, same _ _ _ (law c k (D k))]
    exact combine_eq (narrow k) (Twin.check A) B hn hy
  have hb : (Path.Initial.pairCost c D k)^2 ≤ Path.Initial.pairCost c D k := by
    unfold Path.Initial.pairCost Path.Initial.cost
    rw [advantage_eq_boolDistAdvantage, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit _ _ _)
  linarith [Path.Initial.identity c D k]

theorem circular_iff_remaining
    (hc : negligible (fun j ↦ ENNReal.ofReal (expense c j D))) :
    negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
      (publicSamples j) (fresh j) (D j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (Path.Initial.remainingGap c D j)) := by
  apply Path.Initial.circular_iff
  refine negligible_of_le ?_ (negligible_ofReal_add hc hc)
  intro j
  rw [← two_mul]
  exact ENNReal.ofReal_le_ofReal (transfer c j D)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
