import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointCost

/-! # Only the size of the joint kernel enters the probability bound -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

local notation "draw" => Pair.instanceDraw N M (narrow k)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

noncomputable def jointHit (hk : 1 ≤ k) (H : Builder k) (C : Stack k m) (b l : ℕ) :=
  expectation draw (fun x ↦ if consistent k x.1 (H x.2) b ∧ jointFits k hk H C b l x.2
    then (1:ℝ) else 0)

theorem joint_point (hk : 1 ≤ k) (H : Builder k) (C : Stack k m) (b l : ℕ)
    (x : Secret k × Batch k) :
    (if consistent k x.1 (H x.2) b ∧ jointFits k hk H C b l x.2 then (1:ℝ) else 0) ≤
      l * expectation ($ᵗ ParityLabels k)
        (fun d ↦ if matchesParity k hk (recoveredProposal k hk H C d) x then (1:ℝ) else 0) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  split
  · next h =>
    exact guess_cost (Eigen.unresolved (jointMatrix k hk (C x.2))) (pairParity k hk x.1)
      l h.2.2 (fun d ↦ matchesParity k hk (recoveredProposal k hk H C d) x)
      (recovered_match k hk H C b l x h.1 h.2)
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg (by intro d _; split <;> norm_num))

theorem joint_bound (hk : 1 ≤ k) (H : Builder k) (C : Stack k m) (b l : ℕ)
    (δ : ℝ) (h : ∀ d, parityRate k hk (recoveredProposal k hk H C d) ≤ δ) :
    jointHit k hk H C b l ≤ l * δ := by
  refine (Span.mono_E draw (joint_point k hk H C b l)).trans ?_
  rw [pull_constant,interchange]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Span.mono_E ($ᵗ ParityLabels k) h).trans (expectation_const _ _).le

theorem joint_secure (hl : Hard dimension) (P J L R₀ : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 1 ≤ i) (t : ℕ) (H : Builder i) (C : Stack i t) (b : ℕ),
        t ≤ L.eval i → built i H (P.eval i) → stackReady i C (J.eval i) →
        jointHit i hk H C b (R₀.eval i) ≤ ε i := by
  obtain ⟨δ,hδ,hu⟩ := parity_secure hl (jointCost P J L)
  refine ⟨_,scaled R₀ hδ,?_⟩
  intro i hk t H C b ht hH hc
  exact joint_bound i hk H C b _ (δ i) (fun d ↦ hu i hk _
    (recovered_ready i hk H C P J L ht hH hc d))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
