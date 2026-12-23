import FormalProof4FHE.LWE.GSWOneCircularColorMass
import FormalProof4FHE.LWE.GSWOneCircularSlotBand

/-! # A logarithmic number of colors at the original binary LWE dimension -/

open Filter
open scoped FormalProof4FHE ENNReal Topology

namespace FormalProof4FHE.LWE.GSWOneCircular.Color
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

noncomputable def profile (k : ℕ) :=
  value (cutoff k) (narrow k) (High.observer Slot.full D k)

def colors (P : Polynomial ℕ) (k : ℕ) := Nat.log 2 (P.eval k + 1) + 1

instance (P : Polynomial ℕ) (k : ℕ) : NeZero (colors P k) := ⟨Nat.succ_ne_zero _⟩

def challenge (P : Polynomial ℕ) (k : ℕ) :=
  test (cutoff k) (High.observer Slot.full D k) (colors P k)

noncomputable def cost (P : Polynomial ℕ) (k : ℕ) :=
  LearningWithErrors.realAdvantage
    (binary (dimension k) ((dimension k).choose 2) (narrow k)) (challenge D P k)

theorem loss (P : Polynomial ℕ) (k : ℕ) :
    2 * 16^(colors P k) ≤ (2 * (2 * (P+1))^4).eval k := by
  have h : 2^(colors P k) ≤ 2 * (P.eval k + 1) := by
    rw [colors, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [show 16 = 2^4 by decide, ← pow_mul, Nat.mul_comm 4, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)

theorem error (P : Polynomial ℕ)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D P k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (tail (profile D k) (colors P k))|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc (2 * (2 * (P+1))^4))
  intro k
  refine (ENNReal.ofReal_le_ofReal (comparison (cutoff k) (narrow k)
    (High.observer Slot.full D k) (colors P k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  have h : (2:ℝ) * 16^(colors P k) ≤ ((2 * (2 * (P+1))^4).eval k : ℕ) := by
    exact_mod_cast loss P k
  exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_natCast _)) _

theorem circular_iff_tail (P : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D P k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |tail (profile D k) (colors P k)|) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  have he := error D P hc
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

/-- A schedule may depend on the inverse-polynomial precision demanded
by negligibility. The polynomial B bounds the scaled remaining term. -/
theorem circular_of_remainders (B : Polynomial ℕ) (X : Polynomial ℕ → ℕ → ℝ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (herr : ∀ P, negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (X P k)|))
    (hm : ∀ P, ∀ᶠ k in atTop, (2:ℝ)^(colors P k) * |X P k| ≤ B.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  rw [negligible_ofReal_iff (fun k ↦ show 0 ≤ Core.tableGap Slot.full D k from abs_nonneg _)]
  intro p
  let P := B * Polynomial.X^p * (Polynomial.X + 1)
  have he := (negligible_ofReal_iff (fun k ↦ abs_nonneg _)).mp (herr P) p
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hu := hs.add he
  rw [zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (by positivity)
    (show 0 ≤ Core.tableGap Slot.full D k from abs_nonneg _)) ?_ hu
  filter_upwards [hm P] with k hk
  have hl : (k:ℝ)^p * |X P k| ≤ 1 / ((k:ℝ)+1) := by
    have hn : B.eval k * k^p * (k+1) ≤ 2^(colors P k) := by
      have ht := (Nat.lt_pow_succ_log_self Nat.one_lt_two (P.eval k + 1)).le
      refine le_trans ?_ ht
      simp [P]
    have hn' : ((B.eval k : ℕ) : ℝ) * k^p * (k+1) ≤ 2^(colors P k) := by exact_mod_cast hn
    refine le_trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀' (by positivity : (0:ℝ) < 2^(colors P k))).mpr hk) (by positivity)) ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ ((B.eval k : ℕ) : ℝ)]
    exact hn'
  have ht := le_abs_self (Core.tableGap Slot.full D k - abs (X P k))
  have hx := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (k:ℝ)^p)
  linarith

/-- A polynomial bound on the weighted sum of absolute layer totals suffices.
The color count may grow with the desired inverse-polynomial precision. -/
theorem circular_of_mass (B : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ P, negligible (fun k ↦ ENNReal.ofReal (cost D P k)))
    (hm : ∀ᶠ k in atTop, normSum (profile D k) ≤ B.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine circular_of_remainders D B (fun P k ↦ tail (profile D k) (colors P k))
    hz (fun P ↦ error D P (hc P)) ?_
  intro P
  filter_upwards [hm] with k hk
  exact (mass_bound (profile D k) (colors P k)).trans hk

end FormalProof4FHE.LWE.GSWOneCircular.Color
