import FormalProof4FHE.LWE.GSWOneCircularPhaseVerticesParameters

/-! # Security for stable vertex records below the four-phase cutoff -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseVertices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open StableRecords (order)
open DigitSlice (Observers)
open FreeSet (aux)

/-- A polynomial reader and efficient membership tests may use a stable
record of pN vertices except with negligible probability on the uniform
view. All same-key public rows remain in the game. -/
theorem size_bound (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : p < cutoff)
    (h : ∀ᶠ i in atTop, StableVertices.BySize i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨R⟩ := rates hp
  choose ε he hu using fun z ↦ PhaseGroups.uniform hl (enlarged R z P)
  have hn (z : ℕ) := negligible_ofReal_add
    (scaled (2*limit R z) (PhaseTrials.error_small (he z)))
    (negligible_ofReal_add
      (show negligible (fun i ↦ ENNReal.ofReal (max (ρ i) 0)) by simpa using hr)
      (IntervalTriangle.zero_private hl P F hf))
  refine PhaseTrials.recover ?_
  refine UniformCharge.criterion
    (fun i ↦ div_nonneg (abs_nonneg _) (by have := PhaseTrials.positive i; positivity)) _ ?_ hn ?_
  · intro z i
    have := PhaseTrials.error_nonneg i (hu z i).1
    unfold IntervalTriangle.baseline
    positivity
  intro z
  filter_upwards [h,PhaseBudget.ready R.ha,eventually_ge_atTop 2,StableVertices.room R.hp,
    fits R z] with i hi hk h₁ hs ho
  obtain ⟨ht,hlow⟩ := trials R z i
  have hh := (show (↑(order R.c z i):ℝ) ≤ i+1 by exact_mod_cast ho.1).trans hs
  have hp := PhaseTrials.priced i (hu z i).2 (hu z i).1 hk ho (hf i) hi
    (circuit R z i P ho.1) R.hq (by positivity) hh ht hlow
    (show (tries R z i:ℝ) ≤ (limit R z).eval i by exact_mod_cast count R z i)
  refine hp.trans (add_le_add (target z i (by omega)) ?_)
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.PhaseVertices
