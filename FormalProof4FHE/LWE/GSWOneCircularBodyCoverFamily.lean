import FormalProof4FHE.LWE.GSWOneCircularBodyCover

/-! # The only remaining block support for a logarithmic family -/

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Cover
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Restriction Interaction

variable {d l N : ℕ → ℕ}
  (E : ∀ k, Fin (N k) → Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)
  (base : ∀ k, Sketch.Mask (modulus k) (dimension k) (Security.count k) →
    Sketch.Vec (modulus k) (Security.count k))

def mainTest (k : ℕ) :=
  audit (n := dimension k) (native k) (publicSamples k) (fresh k)
    (left (native k) (publicSamples k) (E k) (D k) (base k))

def zeroTest (k : ℕ) :=
  audit (n := dimension k) (native k) (publicSamples k) (fresh k)
    (right (native k) (publicSamples k) (E k) (D k) (base k))

noncomputable def budget (k : ℕ) :=
  allowance (native k) (publicSamples k) (E k) (D k) (base k) (fresh k)

noncomputable def error (k : ℕ) :=
  budget E D base k + (1/2:ℝ)^k

noncomputable def remainder (k : ℕ) :=
  all (native k) (publicSamples k) (E k) (D k) (base k) (fresh k) (scale k ^ 3)

variable (P : Polynomial ℕ) (hp : ∀ᶠ k in atTop, 2^N k ≤ P.eval k)
  (hm : negligible (fun k ↦ ENNReal.ofReal (cost (mainTest E D base) k)))
  (hz : negligible (fun k ↦ ENNReal.ofReal (cost (zeroTest E D base) k)))

include hp hm hz

theorem error_negligible : negligible (fun k ↦ ENNReal.ofReal (error E D base k)) := by
  refine negligible_ofReal_add ?_ DiscreteGaussianTail.half_pow_negligible
  have h₁ := wide_negligible (r := d) (mainTest E D base) hm
  have h₂ := wide_negligible (r := dimension) (zeroTest E D base) hz
  apply SearchFiber.decay_of_square _ (fun k ↦ by unfold budget allowance; positivity)
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul (negligible_ofReal_add h₁ h₂) (4 * P^5))
  filter_upwards [hp] with k hk
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let x := expense (native k) (publicSamples k) (E k) (D k) (base k) (fresh k)
  have hx : 0 ≤ x := by
    unfold x expense
    rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  change (((2:ℝ)^N k)^2 * Real.sqrt ((2:ℝ)^N k * 4 * x))^2 ≤
    (((4 * P^5 : Polynomial ℕ).eval k : ℕ) : ℝ) * x
  rw [mul_pow, Real.sq_sqrt (by positivity), Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hu : (2:ℝ)^N k ≤ ((P.eval k : ℕ) : ℝ) := by exact_mod_cast hk
  calc
    _ = 4 * ((2:ℝ)^N k)^5 * x := by ring
    _ ≤ _ := by gcongr

/-- The weight need not be computable. The same two tests work for
all weight choices simultaneously. -/
theorem uniform_bound :
    ∃ e : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (e k)) ∧
      ∀ᶠ k in atTop, ∀ w : Groups (N k) → ℝ, (∀ S, |w S| ≤ 1) → w Finset.univ = 0 →
        |high (native k) (publicSamples k) (E k) (D k) (base k) (fresh k) (scale k ^ 3) w| ≤
          e k := by
  refine ⟨error E D base, error_negligible E D base P hp hm hz, ?_⟩
  filter_upwards [Sketch.low_mass fresh D base] with k hl
  intro w hw hw'
  exact (high_bound _ _ _ _ _ _ _ _ hw hw').trans (add_le_add le_rfl hl)

theorem circular_iff_all :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder E D base k|) := by
  have he : negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (remainder E D base k)|) := by
    refine negligible_of_eventuallyLE ?_ (error_negligible E D base P hp hm hz)
    filter_upwards [Sketch.low_mass fresh D base] with k hl
    exact ENNReal.ofReal_le_ofReal ((comparison (native k) (publicSamples k)
      (E k) (D k) (base k) (fresh k) (scale k ^ 3)).trans (add_le_add le_rfl hl))
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [neg_le_abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
      abs (remainder E D base k))]
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [le_abs_self (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
      abs (remainder E D base k))]


/-- Uniformly in both endpoints, every cumulative sum in the lower band
of the repeated erasure criterion is negligible. -/
theorem lower_negligible [∀ k, NeZero (N k)] :
    ∃ e : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (e k)) ∧
      ∀ᶠ k in atTop, ∀ x : ℝ, x < 1 → ∀ A,
        |Power.cumulative E D base k (Power.lower E x k) A| ≤ e k := by
  obtain ⟨e,he,hu⟩ := uniform_bound E D base P hp hm hz
  refine ⟨e,he,?_⟩
  filter_upwards [hu] with k hk
  intro x hx A
  let w := fun S : Groups (N k) ↦
    if ¬x < Power.rate S ∧ Power.coverage E k A ≤ Power.rate S then (1:ℝ) else 0
  have hw : w Finset.univ = 0 := by
    simp [w, Power.rate, hx]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hk w (by intro S; unfold w; split <;> simp) hw)
  rw [Power.cumulative, Power.lower, Finset.filter_filter, Finset.sum_filter]
  simp only [Power.large, Power.coefficient, Power.coverage, Sketch.response, high, profile, w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp_all

noncomputable def classTotal (k : ℕ) (S : Groups (N k)) :=
  ∑ A ∈ (Power.large k).filter
    (fun A ↦ touched (native k) (publicSamples k) (E k) A = S),
      Power.coefficient D base k A

theorem proper_mass :
    negligible (fun k ↦ ENNReal.ofReal (∑ S ∈ Finset.univ.erase (Finset.univ : Groups (N k)),
      |classTotal E D base k S|)) := by
  obtain ⟨e,he,hu⟩ := uniform_bound E D base P hp hm hz
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hu] with k hk
  apply ENNReal.ofReal_le_ofReal
  let f := classTotal E D base k
  let w := fun S ↦ if S = Finset.univ then (0:ℝ) else if f S < 0 then -1 else 1
  have hw : ∀ S, |w S| ≤ 1 := by intro S; unfold w; split_ifs <;> simp
  refine le_trans ?_ (hk w hw (by simp [w]))
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  trans ∑ S, f S * w S
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Finset.univ : Groups (N k))),
      show w Finset.univ = 0 by simp [w], mul_zero, add_zero]
    refine Finset.sum_congr rfl fun S hs ↦ ?_
    change |f S| = f S * w S
    unfold w
    rw [ite_eq_right (Finset.mem_erase.mp hs).1]
    split
    · rw [abs_of_neg ‹_›, mul_neg_one]
    · rw [abs_of_nonneg (le_of_not_gt ‹_›), mul_one]
  unfold f classTotal
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Cover
