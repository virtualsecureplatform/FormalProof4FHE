import FormalProof4FHE.LWE.GSWOneCircularDiscVerticesParameters

/-! # Reusable security for stable records at every fixed density below one -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscVertices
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

open DigitSlice (Observers)
open FreeSet (aux)

/-- For any fixed p below one, all polynomial observers with stable
records of at most pN vertices on typical uniform inputs have negligible
advantage on the genuine stored game. Membership and the observer both
have polynomial circuits. -/
theorem size_bound (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : p < 1)
    (h : ∀ᶠ i in atTop, StableVertices.BySize i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨R⟩ := rates hp
  exact DiscTrials.criterion hl P F hf hr h
    (((R.pos.trans R.first).trans R.second).le) R.third R.last R.pair (feasible R)

/-- Reusable correctness and fresh-key security for this class of readers.
The observer and membership tests may have different polynomial bounds. -/
theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P H : Polynomial ℕ) (F : Observers), Small F P →
      ∀ (ρ : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ρ i)) →
        ∀ p : ℝ, p < 1 →
          (∀ᶠ i in atTop, StableVertices.BySize i (H.eval i) p (ρ i) (F i)) →
          DigitSlice.Secure noise F := by
  refine ⟨Operational.interval_correct,?_⟩
  intro P H F hf ρ hr p hp h
  refine size_bound hl (P+H) F ?_ hr hp ?_
  · intro i
    exact PhaseTangent.enlarge i (hf i) (by rw [Polynomial.eval_add]; omega)
  filter_upwards [h] with i hi
  obtain ⟨B,D,hd,he,hs,ht⟩ := hi
  exact ⟨B,D,hd,fun j ↦ PhaseTangent.enlarge i (he j)
    (by rw [Polynomial.eval_add]; omega),hs,ht⟩

end FormalProof4FHE.LWE.GSWOneCircular.DiscVertices
