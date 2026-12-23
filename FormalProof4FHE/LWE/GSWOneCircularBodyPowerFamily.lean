import FormalProof4FHE.LWE.GSWOneCircularBodyPower
import FormalProof4FHE.LWE.GSWOneCircularSearchScale

/-! # Concentrating the stored-key comparison on high block coverage -/

open OracleComp Filter
open scoped FormalProof4FHE ENNReal Topology
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Power
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Restriction

/-- A different polynomial reduction is permitted for each decay exponent. -/
theorem decay (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (P : Polynomial ℕ)
    (u : ℕ → ℕ → ℝ) (hu : ∀ b k, 0 ≤ u b k)
    (hn : ∀ b, negligible (fun k ↦ ENNReal.ofReal (u b k)))
    (he : ∀ b, ∀ᶠ k in atTop, a k ≤ u b k + P.eval k * (1/2:ℝ)^Query.depth b k) :
    negligible (fun k ↦ ENNReal.ofReal (a k)) := by
  let v := fun k ↦ a k / (((P.eval k : ℕ):ℝ)+1)
  have hv (k : ℕ) : 0 ≤ v k := div_nonneg (ha k) (by positivity)
  have h : negligible (fun k ↦ ENNReal.ofReal (v k)) := by
    rw [negligible_ofReal_iff hv]
    intro b
    have ht := (negligible_ofReal_iff (hu b)).mp (hn b) b
    have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
    have hj := ht.add hs
    rw [zero_add] at hj
    refine squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (by positivity) (hv k)) ?_ hj
    filter_upwards [he b, eventually_ge_atTop 1] with k hk hk'
    have hx : v k ≤ u b k + (1/2:ℝ)^Query.depth b k := by
      unfold v
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hu b k, mul_nonneg (hu b k) (Nat.cast_nonneg (α := ℝ) (P.eval k)),
        show 0 ≤ (1/2:ℝ)^Query.depth b k by positivity]
    refine (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (k:ℝ)^b)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    have hb : k^b * (k+1) ≤ 2^Query.depth b k := by
      refine le_trans ?_ ((Nat.le_succ _).trans (Query.depth_lower b k).le)
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hk' (show b ≤ 2*b by omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    exact_mod_cast hb
  refine negligible_of_le ?_ (negligible_polynomial_mul h (P+1))
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Polynomial.eval_add, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
  unfold v
  rw [mul_div_cancel₀ _ (by positivity)]

variable {d l N : ℕ → ℕ} [∀ k, NeZero (N k)]
  (E : ∀ k, Fin (N k) → Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)
  (base : ∀ k, Sketch.Mask (modulus k) (dimension k) (count k) →
    Sketch.Vec (modulus k) (count k)) (c b : ℕ)

def rounds (k : ℕ) := c * Query.depth b k

def mainTest (k : ℕ) :=
  run (left (native k) (publicSamples k) (E k) (D k) (base k)) (rounds c b k) ∅

def zeroTest (k : ℕ) :=
  run (right (native k) (publicSamples k) (E k) (D k) (base k)) (rounds c b k) ∅

noncomputable def residual (k : ℕ) :=
  tail (native k) (publicSamples k) (E k) (D k) (base k) (fresh k) (rounds c b k) (scale k ^ 3)

noncomputable def gap (k : ℕ) :=
  |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
    abs (residual E D base c b k)|

theorem comparison
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost (mainTest E D base c b) k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (cost (zeroTest E D base c b) k))) :
    negligible (fun k ↦ ENNReal.ofReal (gap E D base c b k)) := by
  have h₁ := wide_negligible (r := d) (mainTest E D base c b) hc
  have h₂ := wide_negligible (r := dimension) (zeroTest E D base c b) hz
  refine negligible_of_eventuallyLE ?_ (negligible_add
    (negligible_polynomial_mul (negligible_ofReal_add h₁ h₂) ((Query.poly b)^c))
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Sketch.low_mass fresh D base] with k hl
  refine (ENNReal.ofReal_le_ofReal (bound (native k) (publicSamples k) (E k)
    (D k) (base k) (fresh k) (rounds c b k) (scale k ^ 3))).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal hl))
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, Polynomial.eval_pow]
  have hu : (2:ℝ)^rounds c b k ≤ ((Query.poly b).eval k ^ c : ℕ) := by
    rw [rounds, Nat.mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (Query.depth_upper b k)) c
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hu) (by positivity)


theorem weighted {α : Type} (s : Finset α) (f w : α → ℝ) (u B : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ B) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ u)
    (ht : ∀ i ∈ s, |∑ j ∈ s with w i ≤ w j, f j| ≤ B)
    (t : ℕ) (hp : 0 < t) :
    |∑ i ∈ s, f i * w i ^ t| ≤ B * u ^ t := by
  have h := Internal.Shuffle.level_bound s f (fun i ↦ w i ^ t) 0 (u^t) B hb
    (by positivity) (fun i hi ↦ ⟨pow_nonneg (hw i hi).1 _,
      pow_le_pow_left₀ (hw i hi).1 (hw i hi).2 _⟩) (by
        intro i hi
        have he : s.filter (fun j ↦ w i ^ t ≤ w j ^ t) = s.filter (fun j ↦ w i ≤ w j) :=
          Finset.filter_congr fun j hj ↦
            pow_le_pow_iff_left₀ (hw i hi).1 (hw j hj).1 hp.ne'
        rw [he]
        exact ht i hi)
  simpa only [sub_zero] using h

def large (k : ℕ) := Finset.univ \ Internal.Shuffle.small (count k) (scale k ^ 3)

noncomputable def coverage (k : ℕ) (A : Interaction.Groups (count k)) :=
  rate (touched (native k) (publicSamples k) (E k) A)

noncomputable def coefficient (k : ℕ) :=
  Interaction.coeff (Sketch.response fresh D base k)

noncomputable def cumulative (k : ℕ) (s : Finset (Interaction.Groups (count k)))
    (A : Interaction.Groups (count k)) :=
  ∑ B ∈ s with coverage E k A ≤ coverage E k B, coefficient D base k B

noncomputable def upper (x : ℝ) (k : ℕ) :=
  (large k).filter fun A ↦ x < coverage E k A

noncomputable def lower (x : ℝ) (k : ℕ) :=
  (large k).filter fun A ↦ ¬x < coverage E k A

theorem split_bound (x : ℝ) (hx : 0 ≤ x) (hc : x^c ≤ 1/2) (hc' : 0 < c)
    (k : ℕ) (B H : ℝ) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hl : ∀ A ∈ lower E x k, |cumulative E D base k (lower E x k) A| ≤ B)
    (hu : ∀ A ∈ upper E x k, |cumulative E D base k (upper E x k) A| ≤ H) :
    |residual E D base c b k| ≤ H + B * (1/2:ℝ)^Query.depth b k := by
  have hp : 0 < rounds c b k := Nat.mul_pos hc' (Nat.succ_pos _)
  have hn (A : Interaction.Groups (count k)) : 0 ≤ coverage E k A := by
    unfold coverage rate
    positivity
  change |∑ A ∈ large k, coefficient D base k A * coverage E k A ^ rounds c b k| ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun A ↦ x < coverage E k A)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hv := weighted (upper E x k) (coefficient D base k)
      (coverage E k) 1 H zero_le_one hh (fun A _ ↦ ⟨hn A, rate_le _⟩) hu _ hp
    rw [one_pow, mul_one] at hv
    exact hv
  refine (weighted (lower E x k) (coefficient D base k) (coverage E k) x B hx hb
    (fun A h ↦ ⟨hn A, le_of_not_gt (Finset.mem_filter.mp h).2⟩) hl _ hp).trans ?_
  rw [rounds, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hx _) hc _) hb

theorem circular_of_coverage (x : ℝ) (hx : 0 ≤ x) (hc : x^c ≤ 1/2) (hc' : 0 < c)
    (P : Polynomial ℕ) (H : ℕ → ℝ) (hh : ∀ k, 0 ≤ H k)
    (hn : negligible (fun k ↦ ENNReal.ofReal (H k)))
    (hl : ∀ᶠ k in atTop, ∀ A ∈ lower E x k,
      |cumulative E D base k (lower E x k) A| ≤ P.eval k)
    (hu : ∀ᶠ k in atTop, ∀ A ∈ upper E x k,
      |cumulative E D base k (upper E x k) A| ≤ H k)
    (hm : ∀ j, negligible (fun k ↦ ENNReal.ofReal (cost (mainTest E D base c j) k)))
    (hz : ∀ j, negligible (fun k ↦ ENNReal.ofReal (cost (zeroTest E D base c j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine decay _ (fun k ↦ abs_nonneg _) P (fun j k ↦ gap E D base c j k + H k)
    (fun j k ↦ add_nonneg (abs_nonneg _) (hh k))
    (fun j ↦ negligible_ofReal_add (comparison E D base c j (hm j) (hz j)) hn) ?_
  intro j
  filter_upwards [hl,hu] with k h₁ h₂
  have he := split_bound E D base c j x hx hc hc' k (P.eval k : ℕ) (H k)
    (Nat.cast_nonneg _) (hh k) h₁ h₂
  have ht := le_abs_self (advantage (native k) (dimension k) (publicSamples k)
    (fresh k) (D k) - abs (residual E D base c j k))
  unfold gap
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Power
