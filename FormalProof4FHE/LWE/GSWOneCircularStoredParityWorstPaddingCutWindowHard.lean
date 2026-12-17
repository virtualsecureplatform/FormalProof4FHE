import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowSquare

/-! # Native binary LWE security with every observable product retained -/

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


open Tangent.Clique.Direct.Flip.Original (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem tossed_mean (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k) :
    tossedHit k hk r g =
      𝔼 b : Coins k, affineHit k hk r (fun _ ↦ coinModel k b) g := by
  simp only [tossedHit,affineHit,rowMean]
  have swap {α : Type} [Fintype α] (p : ProbComp α) (F : Coins k → α → ℝ) :
      (𝔼 z, expectation p (F z)) = expectation p (fun x ↦ 𝔼 z, F z x) := by
    simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]
  rw [swap]
  apply congrArg (expectation _)
  funext s
  rw [swap]
  apply congrArg (expectation _)
  funext e
  rw [Finset.expect_comm]


theorem tossed_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        tossedHit i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plain_list_hard hl (injectCost+J) ((size+1)*M)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r g hg
  rw [tossed_mean]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Coins i)) (ε i)]
  apply Finset.expect_le_expect
  intro b _
  obtain ⟨f,hf,ht⟩ := affine_transfer i hk r J M (fun _ ↦ coinModel i b) g hg
  exact ht.trans (hi' hk r f hf)

theorem retained_hard (hl : Hard dimension) (J M P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (R : Observation i)
        (g : Fin (M.eval i) → System i → Secret i), regularObservation i R →
        Real.exp (∑ j, boundaryMass i R j) ≤ ((P.eval i : ℕ):ℝ) →
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        retainedHit i hk r R g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := tossed_hard hl J M
  let δ := fun i ↦ ((P.eval i : ℕ):ℝ)*ε i
  refine ⟨fun i ↦ Real.sqrt (δ i),?_,?_⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    refine negligible_of_le ?_ (scaled P hε)
    intro i
    rcases le_total 0 (δ i) with hi'|hi'
    · rw [Real.sq_sqrt hi']
    simp [Real.sqrt_eq_zero_of_nonpos hi']
  filter_upwards [h] with i hi'
  intro hk r R g hr hp hg
  have hsq := retained_square i hk r R hr g
  have ht := hi' hk r g hg
  have hn : 0 ≤ tossedHit i hk r g := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans hsq) (Real.exp_pos _)
  exact Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul hp ht hn (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
