import FormalProof4FHE.LWE.GSWOneCircularProjection
import FormalProof4FHE.LWE.GSWOneCircularOrientedFamily

/-! # One binary LWE challenge for a whole list of endpoint assignments -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Compose
open Color Interaction Oriented Projection Extrapolate

variable {q d r : ℕ} [NeZero q] [NeZero r] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "S" => LearningWithErrors.distr (binary d (d.choose 2) χ)
local notation "Z" => LearningWithErrors.uniformDistr (binary d (d.choose 2) χ)
local notation "C" => coeff (value a χ K)

def base (o : Plan d) (R : Groups N) (U : Labels r) :=
  mix fun t : Fin d → Fin r ↦ Oriented.force o a K
    (Finset.univ.filter fun i ↦ i ∉ R ∨ t (owner o i) ∉ first r U.card)

theorem base_delta (o : Plan d) (R : Groups N) (U : Labels r) (hu : U.card ≤ r) :
    delta S Z (base a K o R U) = Color.response (grouped C (owner o) R) U := by
  rw [base, mix_delta, average _ U hu]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  rw [← force_law]
  refine Finset.expect_congr rfl fun w _ ↦ ?_
  unfold grouped sumOn
  rw [← expand (value a χ K)]
  congr 1
  ext i
  simp [select]
  tauto

/-- Restrict the recursive call to rows of the selected colors. -/
def restrictTo (o : Plan d) (R : Groups N)
    (T : Groups (d.choose 2) → Raw → ProbComp Bool) (U : Labels r) :=
  mix fun φ : Fin d → Palette r ↦ T (Color.select (owner o) R (retain φ U))

def scale (r : ℕ) := 2 * 16^r + 1

instance (r : ℕ) : NeZero (scale r) := ⟨Nat.succ_ne_zero _⟩

/-- On ticket zero recurse directly. Otherwise sample a signed color term.
Each execution follows only one branch and passes the same input down. -/
def test (r : ℕ) [NeZero r] : List (Plan d) → Groups N → Raw → ProbComp Bool
  | [], _ => fun _ ↦ pure false
  | o :: L, R =>
    gate (2 * 16^r) (test r L R)
      (project (r := r) (fun U ↦ thin ((scale r)^L.length) (base a K o R U))
        (restrictTo o R (test r L)))

theorem step (o : Plan d) (R : Groups N) (L : List (Plan d))
    (ih : ∀ T : Groups N, (scale r : ℝ)^L.length * delta S Z (test a K r L T) =
      sumOn C T - sumOn (sweep C r (L.map owner)) T)
    (U : Labels r) (hu : U.card ≤ r) :
    (scale r : ℝ)^L.length *
      (delta S Z (thin ((scale r)^L.length) (base a K o R U)) -
        delta S Z (restrictTo o R (test a K r L) U)) =
      Color.response (grouped (sweep C r (L.map owner)) (owner o) R) U := by
  rw [mul_sub, ← Nat.cast_pow, thin_delta, Nat.cast_pow, base_delta a χ K o R U hu,
    restrictTo, mix_delta]
  unfold Color.response grouped
  rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun φ _ ↦ ?_
  rw [ih, sub_sub_cancel]

theorem identity (r : ℕ) [NeZero r] (L : List (Plan d)) (R : Groups N) :
    (scale r : ℝ)^L.length * delta S Z (test a K r L R) =
      sumOn C R - sumOn (sweep C r (L.map owner)) R := by
  induction L generalizing R with
  | nil => simp [test, delta, score, sumOn, sweep]
  | cons o L ih =>
    have hp := project_delta S Z _ _ _ _ (step a χ K o R L ih)
    rw [grouped_tail, show grouped (sweep C r (L.map owner)) (owner o) R Finset.univ =
      sumOn (sweep C r (L.map owner)) R by simp [grouped, Color.select]] at hp
    have hs : (scale r : ℝ) = ((2 * 16^r : ℕ) : ℝ) + 1 := by simp [scale]
    rw [test, List.length_cons, pow_succ, mul_assoc, hs,
      gate_delta, ← hs, mul_add, ih R, List.map_cons, sweep_cons]
    rw [mul_left_comm, show ((2 * 16^r : ℕ) : ℝ) = 2 * 16^r by norm_cast, hp]
    ring

theorem comparison (r : ℕ) [NeZero r] (L : List (Plan d)) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      abs (remainder a χ K r L)| ≤ (scale r : ℝ)^L.length *
        LearningWithErrors.realAdvantage (binary d N χ) (test a K r L Finset.univ) := by
  rw [← clean, advantage_eq_boolDistAdvantage]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold remainder
  rw [show value a χ K Finset.univ = sumOn C Finset.univ from expand _ _,
    ← identity, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (scale r : ℝ)^L.length)]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Compose
