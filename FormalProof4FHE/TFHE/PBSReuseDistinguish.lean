module
public import FormalProof4FHE.TFHE.PBSTwoWeightsArbitrary
public import FormalProof4FHE.TFHE.PBSProgramWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Reuse
open Double Triple.Dormant Hybrid Transcript Harmonic
open scoped Classical
set_option exponentiation.threshold 18000

variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)

/-- Survival probability under fresh per-gate KSK masks (`Logged.sample`),
averaged over the base setup, primary inputs, ring masks, and all primitive errors. -/
def freshSurvival (os : List Op) : ℝ :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    𝔼 z, flag (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
      (Logged.sample t a.1 (Hybrid.input bits a) os.reverse z))

/-- Survival probability under the single reused stock KSK mask table (`Logged.played`),
averaged over the exact same base draw. -/
def realSurvival (os : List Op) : ℝ :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    𝔼 W, flag (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
      (Logged.played t a.1 (Hybrid.input bits a) os.reverse W))

/-- Concrete whole-experiment distinguishing advantage of the circuit evaluator
`Logged.safe` between fresh per-gate KSK masks and the single reused stock KSK table. -/
def distinguish (os : List Op) : ℝ :=
  |freshSurvival t d bits rows os - realSurvival t d bits rows os|

/-- Base-wise (conditional on fixed secret, inputs, ring masks, and errors)
distinguishing advantage averaged over the base draw. -/
def absAdvantage (os : List Op) : ℝ :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    |(𝔼 z, flag (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
        (Logged.sample t a.1 (Hybrid.input bits a) os.reverse z))) -
     (𝔼 W, flag (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
        (Logged.played t a.1 (Hybrid.input bits a) os.reverse W)))|

theorem distinguish_nonneg (os : List Op) : 0 ≤ distinguish t d bits rows os :=
  abs_nonneg _

theorem mean_sub {f g : Hybrid.Base n → ℝ} :
    Hybrid.mean rows (fun a => f a - g a) = Hybrid.mean rows f - Hybrid.mean rows g := by
  have h1 : Hybrid.mean rows (fun a => f a - g a) + Hybrid.mean rows g = Hybrid.mean rows f := by
    rw [← Hybrid.mean_add]
    have heq : (fun a => f a - g a + g a) = f := funext fun a => sub_add_cancel _ _
    exact congrArg (Hybrid.mean rows) heq
  linarith only [h1]

theorem absAdvantage_nonneg (os : List Op) : 0 ≤ absAdvantage t d bits rows os := by
  rw [← Logged.normalized rows n 0]
  exact Hybrid.mean_le rows fun _ => abs_nonneg _

theorem distinguish_le_absAdvantage (os : List Op) :
    distinguish t d bits rows os ≤ absAdvantage t d bits rows os := by
  unfold distinguish absAdvantage
  apply abs_le.mpr
  constructor
  · rw [neg_le, neg_sub]
    unfold realSurvival freshSurvival
    rw [← mean_sub rows]
    refine Hybrid.mean_le rows fun a => ?_
    rw [← neg_sub]
    exact neg_le_abs _
  · unfold realSurvival freshSurvival
    rw [← mean_sub rows]
    exact Hybrid.mean_le rows fun a => le_abs_self _

theorem freshSurvival_eq (os : List Op) :
    freshSurvival t d bits rows os =
      1 - Hybrid.mean rows (Logged.loss t d bits os) := by
  unfold freshSurvival Logged.loss
  have he : (fun a : Hybrid.Base n =>
      𝔼 z, flag (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
        (Logged.sample t a.1 (Hybrid.input bits a) os.reverse z))) =
      (fun a : Hybrid.Base n =>
        (1 : ℝ) - (1 - Hybrid.weight t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os (fun _ => 1))) := by
    funext a
    have hs := Logged.survival t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
    rw [List.reverse_reverse] at hs
    linarith only [hs]
  rw [he, mean_sub rows, Logged.normalized rows n 1]

theorem freshFailure_le {p q : ℕ} (H : Hybrid.Budget d p q) (os : List Op) :
    1 - freshSurvival t d bits rows os ≤ os.length * (1 / 2 ^ p) := by
  rw [freshSurvival_eq]
  linarith only [Logged.loss_bound t d bits rows H os]

theorem real_risk_add_survival (os : List Op) (a : Hybrid.Base n) :
    Hybrid.risk t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os +
      (𝔼 W, flag (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
        (Logged.played t a.1 (Hybrid.input bits a) os.reverse W))) ≤ 1 := by
  rw [Hybrid.risk, ← Finset.expect_add_distrib]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  by_cases hp : Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse
      (Logged.played t a.1 (Hybrid.input bits a) os.reverse W)
  · have hf := Logged.correct t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse W hp
    rw [List.reverse_reverse] at hf
    rw [flag_true hp, flag_false hf, zero_add]
  rw [flag_false hp, add_zero]
  unfold flag; split <;> norm_num

/-- Master arbitrary-size, arbitrary-wiring conditional reduction over unchanged `stockLaw`:
for any circuit `os : List Op` of arbitrary length and depth, the real failure probability is
bounded by the fresh-KSK failure bound `os.length / 2^p` plus the single distinguishing
advantage `distinguish t d bits rows os`. -/
theorem stock_le {p q : ℕ} (H : Hybrid.Budget d p q) (os : List Op) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1 / 2 ^ p) + distinguish t d bits rows os := by
  rw [Hybrid.experiment t d bits rows H.low os]
  unfold Hybrid.tailMean
  simp only [Hybrid.tailRisk, Hybrid.weight, logic]
  have hsum :
      Hybrid.mean rows (fun a : Hybrid.Base n =>
        Hybrid.risk t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os) +
      realSurvival t d bits rows os ≤ 1 := by
    unfold realSurvival
    rw [← Hybrid.mean_add]
    exact (Hybrid.mean_le rows (real_risk_add_survival t d bits os)).trans_eq
      (Logged.normalized rows n 1)
  have hdiff : freshSurvival t d bits rows os - realSurvival t d bits rows os ≤
      distinguish t d bits rows os := le_abs_self _
  have hfr := freshFailure_le t d bits rows H os
  linarith only [hsum, hdiff, hfr]

/-- Deduplicated cone version of `stock_le`: automatically compresses `os` to
`Cone.distinct n os` (so repeated identical gates are charged only once). -/
theorem compact_le {p q : ℕ} (H : Hybrid.Budget d p q) (os : List Op) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1 / 2 ^ p) +
        distinguish t d bits rows (Cone.distinct n os) :=
  (measureReal_mono (Profile.compact bits t H.low os)).trans
    (stock_le t d bits rows H (Cone.distinct n os))

/-- Compatibility with existing unconditional `Harmonic.compare`: any fixed residual
superset `A` unconditionally discharges `absAdvantage` (and hence `distinguish`). -/
theorem absAdvantage_le_harmonic (os : List Op) (A : Finset (Tuple os.reverse.length))
    (ha : ∀ (a : Hybrid.Base n) (y : Log os.reverse.length ColumnLaw.Cell),
      Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse y →
      Harmonic.residual (Harmonic.requests (Logged.plan t a.1 (Hybrid.input bits a) os.reverse y)) ⊆ A) :
    absAdvantage t d bits rows os ≤ 630 * Harmonic.weight A := by
  unfold absAdvantage
  refine (Hybrid.mean_le rows fun a : Hybrid.Base n => ?_).trans_eq (Logged.normalized rows n _)
  have hc := Harmonic.compare (Logged.setup a.1) (Logged.errors a.1)
    (Logged.plan t a.1 (Hybrid.input bits a) os.reverse)
    (Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse)
    (Logged.prior t a.1 (Hybrid.input bits a) os.reverse) (ha a)
  rw [abs_sub_comm] at hc
  exact hc

theorem distinguish_le_harmonic (os : List Op) (A : Finset (Tuple os.reverse.length))
    (ha : ∀ (a : Hybrid.Base n) (y : Log os.reverse.length ColumnLaw.Cell),
      Logged.safe t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse y →
      Harmonic.residual (Harmonic.requests (Logged.plan t a.1 (Hybrid.input bits a) os.reverse y)) ⊆ A) :
    distinguish t d bits rows os ≤ 630 * Harmonic.weight A :=
  (distinguish_le_absAdvantage t d bits rows os).trans
    (absAdvantage_le_harmonic t d bits rows os A ha)

end Circuit.Reuse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
