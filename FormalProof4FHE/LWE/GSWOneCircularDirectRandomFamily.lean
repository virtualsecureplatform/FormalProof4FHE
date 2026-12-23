import FormalProof4FHE.LWE.GSWOneCircularDirectRandomGame

/-! # A square-root saving in the number of active prediction groups -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate BinaryGuessCheck

section Finite
variable {n d : ℕ} (h : d ≤ n) (S : Groups d) {q : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

variable {m b : ℕ}

theorem inhabited (hm : m ≤ d) : (layer d m).Nonempty := by
  rw [← Finset.card_pos, Interaction.count]
  exact Nat.choose_pos hm

theorem jensen (hm : m ≤ d) (f : Groups d → ℝ) :
    (𝔼 S ∈ layer d m, f S)^2 ≤ 𝔼 S ∈ layer d m, (f S)^2 := by
  let μ := 𝔼 S ∈ layer d m, f S
  have ht : 0 ≤ 𝔼 S ∈ layer d m, ((f S)^2 - 2*μ*f S + μ^2) :=
    Finset.expect_nonneg fun S _ ↦ by nlinarith [sq_nonneg (f S - μ)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_const (inhabited hm)] at ht
  change μ^2 ≤ _
  change 0 ≤ _ - 2*μ*μ + μ^2 at ht
  linarith

noncomputable def tail (m : ℕ) :=
  𝔼 S ∈ layer d m, 𝔼 s, residual h g p D χ S s

noncomputable def remaining (m : ℕ) :=
  𝔼 S ∈ layer d m, groupBias h S g p D χ

theorem tail_bound (hm : m ≤ d) (hb : m^2 ≤ d*b) :
    (tail h g p D χ m)^2 ≤ (4:ℝ)^b * energy g p D χ d := by
  rw [tail, Finset.expect_comm]
  refine (mean_square _).trans (le_trans ?_ (square h g p D χ hm hb))
  exact Finset.expect_le_expect fun s _ ↦ jensen hm _

theorem comparison (hm : m ≤ d) :
    |curve g p W D ∅ - tail h g p D W m - remaining h g p D W m| ≤
      ((d:ℝ)+2) * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [tail, remaining, ← Finset.expect_const (inhabited hm) (curve g p W D ∅),
    ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le (inhabited hm)
    fun S _ ↦ bounded h S g p D R rounds)

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {d m : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)
  (hm : ∀ k, m k ≤ d k) (c : ℕ)

def budget (c k : ℕ) := c * (Nat.log 2 (k+1) + 1)

theorem polynomial (k : ℕ) :
    4^budget c k ≤ ((4 * (Polynomial.X + 1)^2)^c : Polynomial ℕ).eval k := by
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [budget, mul_comm c, pow_mul, pow_succ, mul_comm]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  rw [show 4 = 2^2 by decide, ← pow_mul, mul_comm 2, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

variable (hb : ∀ k, (m k)^2 ≤ d k * budget c k)

noncomputable def late (m : ℕ → ℕ) (k : ℕ) :=
  tail (h k) (native k) (publicSamples k) (D k) (fresh k) (m k)

noncomputable def early (m : ℕ → ℕ) (k : ℕ) :=
  remaining (h k) (native k) (publicSamples k) (D k) (fresh k) (m k)

include hm hb in
theorem late_decay (hc : negligible (fun k ↦ ENNReal.ofReal (Shared.narrowCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal |late h D m k|) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_le ?_ (negligible_polynomial_mul (Shared.decay h D hc) ((4 * (Polynomial.X + 1)^2)^c))
  intro k
  rw [sq_abs, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (tail_bound (h k) (native k) (publicSamples k) (D k) (fresh k) (hm k) (hb k)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial c k)
    (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)

include hm in
theorem error_decay :
    negligible (fun k ↦ ENNReal.ofReal
      |response D k ∅ - late h D m k - early h D m k|) := by
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible ((size+2)*rowPolynomial))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, size_eq, rowPolynomial_eval,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul (dimension k + 2),
    Nat.cast_add (dimension k) 2, Nat.cast_ofNat, mul_assoc (↑(dimension k) + 2 : ℝ)]
  apply ENNReal.ofReal_le_ofReal
  refine (comparison (h k) (native k) (publicSamples k) (D k) (wideRadius k) (retries k) (hm k)).trans ?_
  refine mul_le_mul (add_le_add (Nat.cast_le.mpr (h k)) le_rfl) ?_ (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

include hm hb in
theorem circular_iff_random (hc : negligible (fun k ↦ ENNReal.ofReal (Shared.narrowCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |early h D m k|) := by
  simp_rw [← origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_ofReal_add (error_decay h D hm) (late_decay h D hm c hb hc))
  intro k
  apply ENNReal.ofReal_le_ofReal
  change |response D k ∅ - early h D m k| ≤
    |response D k ∅ - late h D m k - early h D m k| + |late h D m k|
  generalize response D k ∅ = a, early h D m k = b, late h D m k = c
  simpa only [sub_right_comm a c b, sub_add_cancel] using abs_add_le (a - c - b) c

def removed (c d k : ℕ) := min d (Nat.sqrt (d * budget c k))

theorem sqrt_log_cutoff (hc : negligible (fun k ↦ ENNReal.ofReal (Shared.narrowCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |early h D (fun t ↦ removed c (d t) t) k|) := by
  refine circular_iff_random h D (fun k ↦ min_le_left _ _) c ?_ hc
  intro k
  exact (Nat.pow_le_pow_left (min_le_right _ _) 2).trans (Nat.sqrt_le' _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
