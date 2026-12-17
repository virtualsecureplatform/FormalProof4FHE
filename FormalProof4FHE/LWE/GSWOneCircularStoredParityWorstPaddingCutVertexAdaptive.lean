import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexTree

/-! # Adaptive vertex recovery and the probability of preserving a genuine answer -/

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


theorem adaptive_window_hard (hl : Hard dimension) (J M Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (d : ℕ)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        2^d ≤ Q.eval i → adaptiveVertices i (windowObs i (windowSize i)) d g →
        genuineSuccess i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := window_certificate_hard hl J M Q
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r d g hg hd ha
  refine le_trans ?_ (hi' hk r g hg)
  unfold genuineSuccess certifiedHit rowMean
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  apply Finset.expect_le_expect
  intro A _
  simp only [flag]
  split
  · rename_i hx
    rw [ite_eq_left (adaptive_certificate i _ (window_regular i _) _ hd g ha s _ A hx)]
  split <;> norm_num

def preservesAnswer (R : Observation k) (p : ℕ)
    (f : System k → Secret k) (g : Fin m → System k → Secret k)
    (s : Secret k) (e : NoiseT) (A : Coefficients k) :=
  ∃ U : Finset (Fin N), 2^U.card ≤ p ∧ ∀ t : Secret k,
    sameObservation k R (equations k A s e) (vertexRows k A s e t) →
    allIncident k U (equations k A s e) (vertexRows k A s e t) →
    ∃ a, g a (vertexRows k A s e t) = f (equations k A s e)

noncomputable def preservationMass (hk : 3 ≤ k) (r : Slots k) (R : Observation k) (p : ℕ)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (preservesAnswer k R p f g s e A))

theorem preservation_fixed (R : Observation k) (p : ℕ)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) (s : Secret k) (e : NoiseT)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ narrowPrecision k) :
    (𝔼 A, flag (preservesAnswer k R p f g s e A)) ≤
    (𝔼 A, flag (vertexCertificate k R p g s e A)) + equationRisk k f (narrowPrecision k) := by
  unfold equationRisk
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  split
  · rename_i hd
    unfold preservesAnswer vertexCertificate
    rw [hd s e he,add_zero]
  unfold flag
  split <;> split <;> norm_num

theorem preservation_bound (hk : 3 ≤ k) (r : Slots k) (R : Observation k) (p : ℕ)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) :
    preservationMass k hk r R p f g ≤
      certifiedHit k hk r R p g + equationRisk k f (narrowPrecision k) := by
  unfold preservationMass certifiedHit rowMean
  rw [← expectation_const ($ᵗ Secret k) (equationRisk k f (narrowPrecision k)),
    ← expectation_add]
  apply Span.mono_E
  intro s
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k))
    (equationRisk k f (narrowPrecision k)),← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact preservation_fixed k R p f g s _ (fun j ↦
      (trim_norm k hk _).trans (narrow_support_bound k _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (r j))))
  simp [probOutput_eq_zero_of_not_mem_support he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
