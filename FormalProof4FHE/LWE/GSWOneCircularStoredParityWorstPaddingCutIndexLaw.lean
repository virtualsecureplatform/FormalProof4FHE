import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexWires

/-! # Binary LWE advantage for projected rows with exterior disclosure -/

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

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


def cross_rowNoise (hk : ww ≤ width ℓ) (r : Places) (e : Err) : NoiseT :=
  fun j ↦ cross_trim k hk (e (r j))

noncomputable def cross_rowMean (hk : ww ≤ width ℓ) (r : Places)
    (G : Secret k → (NoiseT) → Coefficients k → ℝ) :=
  expectation ($ᵗ Secret k) (fun s ↦ expectation (ProbComp.sampleIID M (narrow ℓ)) (fun e ↦
    𝔼 C, G s (cross_rowNoise k hk r e) C))

theorem cross_native (hk : ww ≤ width ℓ) (r : Places) (s : Secret k) (A : Pads) (e : Err) :
    cross_unlabelled k hk r (A,binaryEmbed s ᵥ* A + e) =
      basicRows k (cross_selected k hk r A) s (cross_rowNoise k hk r e) := by
  funext j
  exact Prod.ext rfl (cross_sample_phase k hk s A e (r j))

def cross_exteriorTest (hk : ww ≤ width ℓ) (r : Places) (σ : Order d k)
    (F : extBits → System k → Bool) :=
  Prefix.padWith σ (fun s X ↦ pure (F (disclose k σ s) (cross_unlabelled k hk r X)))

noncomputable def cross_exteriorMean (hk : ww ≤ width ℓ) (r : Places) (σ : Order d k)
    (F : extBits → System k → Bool) :=
  cross_rowMean k hk r (fun s e A ↦ outputValue k (F (disclose k σ s)) (basicRows k A s e))

private theorem cross_swap_avg {α β : Type} [Fintype α] [Fintype β]
    (P : ProbComp α) (Q : ProbComp β) (F : α → β → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
      expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem cross_exterior_gap (hk : ww ≤ width ℓ) (r : Places) (σ : Order d k)
    (F : extBits → System k → Bool) :
    |cross_exteriorMean k hk r σ F - (𝔼 b, uniformMean k (F b))| =
      LearningWithErrors.realAdvantage (binary d M (narrow ℓ)) (cross_exteriorTest k hk r σ F) := by
  let K := fun s (X : Big) ↦ (pure (F (disclose k σ s) (cross_unlabelled k hk r X)) : ProbComp Bool)
  have hr := Prefix.realWith σ (narrow ℓ) K (fun _ _ ↦ by
    simp only [K,disclose,Equiv.symm_apply_apply])
  have hu := Prefix.uniformWith σ (narrow ℓ) K
  rw [show cross_exteriorTest k hk r σ F = Prefix.padWith σ K from rfl,
    advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl hr,probOutput_congr rfl hu,PartialSearch.event,PartialSearch.event]
  apply congrArg abs
  congr 1
  · simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,cross_exteriorMean,cross_rowMean]
    apply congrArg (expectation _)
    funext s
    rw [cross_swap_avg]
    apply congrArg (expectation _)
    funext e
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      ← cross_selected_uniform k hk r]
    simp only [K,cross_native,outputValue]
  simp only [K,disclose,Equiv.symm_apply_apply,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro b _
  exact (cross_selected_system_uniform k hk r (outputValue k (F b))).symm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
