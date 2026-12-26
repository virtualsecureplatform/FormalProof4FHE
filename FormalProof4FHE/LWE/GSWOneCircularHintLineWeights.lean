import FormalProof4FHE.LWE.GSWOneCircularHintLineTune

/-! # A public search that accepts alternative weights on the interval grid -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Blocks Retry IntervalCover

def limit (k : ℕ) := factorBits k ^ 4

theorem positive (k : ℕ) : 0 < limit k := by
  unfold limit factorBits
  positivity

theorem polynomial (k : ℕ) : limit k ≤ ((2*poly)^4).eval k := by
  rw [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat]
  exact Nat.pow_le_pow_left (factor_bounds k).2 _

variable {r : ℕ → ℕ} (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, Proposal k (r k)) (K : ℕ → ℕ) (P : Polynomial ℕ)

def expandK (K : ℕ → ℕ) (k : ℕ) := limit k * K k

def improve (k : ℕ) : Proposal k (r k) := fun A ↦
  Rescale.choose (A,0) (H k A) (first k) (second k) (2^levelAt k)
    (Retry.left (f k) (A,0)) (K k) (limit k) (narrowPrecision k)

def hits (k : ℕ) (c : VecAt k) (B : Fraction.Masks k (r k)) :=
  let A := prepend c B
  passesAtScore f H K k c B ∨
    ∃ t : ℕ, ¬ 2*factorBits k^2 ∣ t ∧
      limit k * objective (A,0) (H k A) (first k) (second k) (t*precision k)
        (f k ∘ c) (K k) (narrowPrecision k) ≤ modulus k * (precision k / 2)

theorem passes {k : ℕ} (hk : Ready k) (c : VecAt k) (B : Fraction.Masks k (r k))
    (h : hits f H K k c B) :
    passesAtScore f (improve f H K) (expandK K) k c B := by
  let A := prepend c B
  have ha : Retry.left (f k) (prepend c B,0) = f k ∘ c := by
    funext i
    simp [Retry.left,prepend]
  simp only [passesAtScore,improve,expandK,ha]
  rcases h with h|⟨t,ht,hs⟩
  · exact (choose_le (A,0) (H k A) _ _ _ (f k ∘ c) (K k) _ _ (positive k)).trans h
  obtain ⟨m,hm,he⟩ := solve hk t ht
  have hu : first k < second k := by change (0:ℕ) < 1; decide
  exact (convert_weight (A,0) (H k A) _ _ _ (f k ∘ c) (K k) _ _ hu (positive k)
    m _ hm.le he).trans hs

def poorHit (k : ℕ) (c : VecAt k) :=
  ((P.eval k:ℕ):ℝ) * Pr[hits f H K k c | $ᵗ Fraction.Masks k (r k)].toReal < 1

private theorem mono_hit {X : Type} (ν : ProbComp X) (p q : X → Prop)
    (m : ℕ) (h : ∀ x, p x → q x) :
    (m:ℝ) * Pr[q | ν].toReal < 1 → (m:ℝ) * Pr[p | ν].toReal < 1 :=
  fun ht ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono probEvent_ne_top (probEvent_mono'' h)) (Nat.cast_nonneg _)) ht

set_option maxHeartbeats 600000 in
theorem circular_of_hits (R S : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hr : ∀ᶠ k in Filter.atTop, r k ≤ R.eval k)
    (hs : ∀ᶠ k in Filter.atTop, K k ≤ S.eval k)
    (hp : ∀ᶠ k in Filter.atTop, (dimension k : ℝ)^2 *
      Pr[poorHit f H K P k | $ᵗ VecAt k].toReal ≤ 1/2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := size r P) (I := Grid (budget r (expandK K)))
        (Line.family (baseAt f (readMasks (search f (improve f H K) (expandK K)))
          (budget r (expandK K)) P) (slopeAt f (readMasks (search f (improve f H K) (expandK K)))
          (budget r (expandK K)) P) (budget r (expandK K)))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  apply circular_of_score f (improve f H K) (expandK K) P R (((2*poly)^4)*S) D hr _ _ hz hc
  · filter_upwards [hs] with k h
    rw [Polynomial.eval_mul]
    exact Nat.mul_le_mul (polynomial k) h
  · filter_upwards [hp,eventually_ready] with k h hk
    refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono probEvent_ne_top ?_)
      (sq_nonneg _)) h
    apply probEvent_mono''
    intro c hb
    simp only [poorHit,poorScore] at hb ⊢
    exact mono_hit ($ᵗ Fraction.Masks k (r k)) (hits f H K k c)
      (passesAtScore f (improve f H K) (expandK K) k c) (P.eval k) (passes f H K hk c) hb

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
