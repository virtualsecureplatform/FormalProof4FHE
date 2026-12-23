import FormalProof4FHE.LWE.GSWOneCircularPairBlockFamily
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverFamily

/-! # Multiplicative interval comparison inside the hidden block -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block
open GSWSampling Prediction Reduction Restriction

variable {q d l n r : ℕ} [NeZero q] (u v : Fin d) (a T : ℕ) (S : Solver q d r)
  (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (E R rounds : ℕ) (D : Observer g n p)
local notation "N" => d.choose 2
local notation "H" => (d.choose 2 * (1+r))
local notation "M" => errorCount g n p
local notation "F" => internal e g p
local notation "C" => compile u v a S e g p
local notation "K" => Restriction.reduce e g p D
local notation "Wide" => UniformInterval.sample q R rounds
local notation "ρ" => ENNReal.toReal (rate χ u v a T S) ^ N

open BoundedMoment

theorem widened (hq : 2 ∣ q) (hu : u ≠ v) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2^(j.val-a)*T ≤ 2^a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    (hfit : 2*M*(E+2^a) ≤ R) :
    ρ / 2 * (Pr[= true | real g n p Wide >>= D]).toReal ≤
      LearningWithErrors.realAdvantage (binary d (H+M) χ)
        (trial u v a S e g p (R+(E+2^a)) rounds D) +
        (Pr[= true | ideal g n p >>= D]).toReal + 2*((M:ℝ)*(1/2:ℝ)^rounds) := by
  refine transfer u v a S e g p χ R rounds D _ _ _ fun s ↦ ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_right
    (conditional_rate u v a T S e g p χ E hq hu hb hs hχ s)
      (div_nonneg ENNReal.toReal_nonneg (by norm_num))).trans ?_
  refine WeakCompiler.weighted _ _ _ _ _ (by positivity) fun z hz ↦ ?_
  simp only [draw, bind_assoc, pure_bind]
  rw [PartialSearch.event, PartialSearch.event, div_eq_mul_one_div, mul_comm,
    ← expectation_const_mul, ← expectation_const ($ᵗ Restriction.Masks q d M)
      (2 * ((M:ℝ) * (1/2:ℝ)^rounds)), ← expectation_add]
  refine Span.mono_E _ fun A ↦ ?_
  rw [mul_comm, ← div_eq_mul_one_div]
  exact IntervalCover.bounded R rounds (E+2^a) (Reduction.residual C F (s,z))
    (fun f ↦ K (emit F s A f)) hfit (fun i ↦ Nat.le_of_not_gt fun hi ↦ hz ⟨i,hi⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block
