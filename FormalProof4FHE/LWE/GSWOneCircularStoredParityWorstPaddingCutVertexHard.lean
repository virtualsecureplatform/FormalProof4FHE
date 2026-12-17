import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexSquare

/-! # Binary LWE excludes recovery certified by logarithmically many vertices -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem certified_hard (hl : Hard dimension) (J M P Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (R : Observation i)
        (g : Fin (M.eval i) → System i → Secret i), regularObservation i R →
        Real.exp (∑ j, boundaryMass i R j) ≤ ((P.eval i : ℕ):ℝ) →
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        certifiedHit i hk r R (Q.eval i) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := vertex_guess_hard hl J M
  let B := (Q+1)*P
  let δ := fun i ↦ ((B.eval i : ℕ):ℝ)*ε i
  refine ⟨fun i ↦ Real.sqrt (δ i),?_,?_⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    refine negligible_of_le ?_ (scaled B hε)
    intro i
    rcases le_total 0 (δ i) with hi'|hi'
    · rw [Real.sq_sqrt hi']
    simp [Real.sqrt_eq_zero_of_nonpos hi']
  filter_upwards [h] with i hi'
  intro hk r R g hr hp hg
  have hsq := certified_square i hk r R hr (Q.eval i) g
  have ht := hi' hk r g hg
  have hn : 0 ≤ vertexHit i hk r g := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans hsq) (by positivity)
  refine Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul ?_ ht hn (Nat.cast_nonneg _)))
  simp only [B,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem window_certificate_hard (hl : Hard dimension) (J M Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        certifiedHit i hk r (windowObs i (windowSize i)) (Q.eval i) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := certified_hard hl J M 3 Q
  refine ⟨ε,hε,?_⟩
  filter_upwards [window_eventually,h] with i he hi'
  intro hk r g hg
  exact hi' hk r _ g (window_regular i _) (by simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat]
    using he) hg

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
