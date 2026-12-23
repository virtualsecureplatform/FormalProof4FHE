import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexCertificate

/-! # The cost of preserving an arbitrary collection of incident bodies -/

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


theorem certified_linear (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R) (p : ℕ) (g : Fin m → System k → Secret k) (c : ℝ) :
    2*c*certifiedHit k hk r R p g ≤
      vertexHit k hk r g + c^2 * ((p:ℝ) * Real.exp (∑ j, boundaryMass k R j)) := by
  unfold certifiedHit vertexHit rowMean
  set C := c^2 * ((p:ℝ) * Real.exp (∑ j, boundaryMass k R j))
  rw [← expectation_const ($ᵗ Secret k) C,← expectation_add,← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k)) C,
    ← expectation_add,← expectation_const_mul]
  apply Span.mono_E
  intro e
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (vertex_price_mean k R s (rowNoise k hk r e))
      (Nat.cast_nonneg _)) (sq_nonneg c)))
  simp only [Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  exact certified_point k R hr p g s _ A c

theorem certified_square (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R) (p : ℕ) (g : Fin m → System k → Secret k) :
    (certifiedHit k hk r R p g)^2 ≤
      ((p:ℝ)+1) * Real.exp (∑ j, boundaryMass k R j) * vertexHit k hk r g := by
  let u := ((p:ℝ)+1) * Real.exp (∑ j, boundaryMass k R j)
  have hu : 0 < u := by unfold u; positivity
  let c := certifiedHit k hk r R p g / u
  have h : 2*c*certifiedHit k hk r R p g ≤ vertexHit k hk r g + c^2*u := by
    refine (certified_linear k hk r R hr p g c).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
  unfold c at h
  field_simp at h
  change _ ≤ u * _
  linarith only [h]

open Tangent.Clique.Direct.Flip.Original (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem vertex_guess_mean (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k) :
    vertexHit k hk r g =
      𝔼 b : Secret k, affineHit k hk r (vertexModel k b) g := by
  simp only [vertexHit,vertexRows,affineHit,rowMean]
  have swap {α : Type} [Fintype α] (p : ProbComp α) (F : Secret k → α → ℝ) :
      (𝔼 z, expectation p (F z)) = expectation p (fun x ↦ 𝔼 z, F z x) := by
    simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]
  rw [swap]
  apply congrArg (expectation _)
  funext s
  rw [swap]
  apply congrArg (expectation _)
  funext e
  rw [Finset.expect_comm]


theorem vertex_guess_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        vertexHit i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plain_list_hard hl (injectCost+J) ((size+1)*M)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r g hg
  rw [vertex_guess_mean]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret i)) (ε i)]
  apply Finset.expect_le_expect
  intro b _
  obtain ⟨f,hf,ht⟩ := affine_transfer i hk r J M (vertexModel i b) g hg
  exact ht.trans (hi' hk r f hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
