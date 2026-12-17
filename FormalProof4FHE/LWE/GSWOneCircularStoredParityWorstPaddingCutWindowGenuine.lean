import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowFamily

/-! # Correct answers that persist when only the omitted bits change -/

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

noncomputable def recurringSuccess (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) (p : ℕ) :=
  rowMean k hk r (fun s e A ↦ flag (f (equations k A s e) = s ∧
    1 ≤ (p:ℝ) * (𝔼 b : Coins k, flag (∃ a, g a (randomizedRows k R A s e b) =
      f (equations k A s e)))))

theorem recurring_bound (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) (p : ℕ) :
    recurringSuccess k hk r R f g p ≤ (p:ℝ) * retainedHit k hk r R g := by
  unfold recurringSuccess retainedHit rowMean
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro e
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro A _
  simp only
  unfold flag
  split
  · rename_i h
    obtain ⟨ha,hb⟩ := h
    rw [ha] at hb
    exact hb
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.expect_nonneg
  intro b _
  split <;> norm_num

theorem recurring_window_hard (hl : Hard dimension) (J M P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (f : System i → Secret i) (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        recurringSuccess i hk r (windowObs i (windowSize i)) f g (P.eval i) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := window_hard hl J M
  refine ⟨_,scaled P hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r f g hg
  exact (recurring_bound i hk r _ f g _).trans
    (mul_le_mul_of_nonneg_left (hi' hk r g hg) (Nat.cast_nonneg _))

theorem genuine_window_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        (∀ X Y, sameObservation i (windowObs i (windowSize i)) X Y →
          Set.range (fun a ↦ g a X) = Set.range (fun a ↦ g a Y)) →
        genuineSuccess i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := window_hard hl J M
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r g hg he
  rw [unchanged_recovery i hk r _ (window_regular i _) g he]
  exact hi' hk r g hg

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
