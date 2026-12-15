module
public import FormalProof4FHE.HasteBoots.WhirOpenLogs

@[expose] public section
/-! A single-prefix bound requiring neither completion nor enumeration
of the verifier's recovery failures. -/
namespace FormalProof4FHE.HasteBoots.WhirPrefixCharge
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirLifetimeSearch (output prefixAt nominate)
open WhirAdaptiveSearch (success residualTest residual_hit)
open WhirCertificateInterval (failed lower)
open WhirForcedLifetime (uncertified joint)
open WhirCaseUnion (average)
open WhirOpenLogs (width)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S) (q : ℕ)

theorem replay_bound :
    lower step start q ≤ (∫⁻ w, WhirReplayPool.units step start q w ∂law) / 2^92 := by
  let p := prefixAt step start q
  let target := nominate (S := S) joint
  have unique : WhirForcedSelection.Unique target := by
    rintro (s|c)
    · simp [target,nominate]
    · exact WhirForcedSelection.residual_unique (c.withMode true)
  have eq : failed step start q = success p target residualTest := by
    ext w
    change (∃ c, output step start q w = .inr c ∧ w ∈ WhirCompactSelection.event c) ↔
      ∃ r ∈ target (output step start q w), w ∈ (residualTest r).hit
    cases output step start q w <;>
      simp [target,nominate,joint,WhirCompactSelection.event,WhirSelectionBias.covered_iff,residual_hit]
  rw [← WhirCertificateInterval.failed_mass,eq,WhirForcedSelection.exact_mass p target unique]
  rw [div_eq_mul_inv,← lintegral_mul_const' _ _ (by finiteness)]
  apply lintegral_mono
  intro w
  have h := WhirForcedLifetime.covered step start q w _ (WhirReplayPool.covers step start q w)
  rw [Nat.cast_sum,div_eq_mul_inv] at h
  exact h

theorem prefix_bound :
    lower step start q ≤ average step start q / 2^92 :=
  (replay_bound step start q).trans
    (ENNReal.div_le_div_right (WhirCaseUnion.prefix_bound step start q) _)

theorem bound :
    law (uncertified step start) ≤ average step start q / 2^92 + width step start q :=
  (WhirOpenLogs.bound step start q).trans (add_le_add (prefix_bound step start q) le_rfl)

theorem calibrated
    (budget : average step start q + width step start q * 2^92 ≤ 4096) :
    law (uncertified step start) ≤ 1 / 2^80 := by
  refine (bound step start q).trans ?_
  rw [← ENNReal.mul_div_cancel_right (a := width step start q) (show (2 : ENNReal)^92 ≠ 0 by positivity)
    (by finiteness),← ENNReal.add_div]
  refine (ENNReal.div_le_div_right budget _).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirPrefixCharge
