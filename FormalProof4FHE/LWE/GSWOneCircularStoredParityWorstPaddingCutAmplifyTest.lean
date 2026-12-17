import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyIdeal

/-! # The amplified experiment as an ordinary binary LWE test -/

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

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

noncomputable def experiment (hk : ww ≤ width ℓ) (r : Tape) (σ : Order d k)
    (F : extBits → System k → Bool) :=
  Prefix.padWith σ (fun s X ↦ pure (F (disclose k σ s) (expandRows k hk r X)))

noncomputable def actual (hk : ww ≤ width ℓ) (r : Tape) (σ : Order d k)
    (F : extBits → System k → Bool) :=
  expectation ($ᵗ Secret k) (fun s ↦ expectation Thin (fun e ↦
    𝔼 A : Recycle.Table Vec M, flag (F (disclose k σ s)
      (expandRows k hk r (Recycle.encode (binaryEmbed s) A e)) = true)))

noncomputable def random (hk : ww ≤ width ℓ) (r : Tape) (d : ℕ)
    (F : Prediction.Bits (dimension k - d) → System k → Bool) :=
  𝔼 b, 𝔼 X : Big, flag (F b (expandRows k hk r X) = true)

theorem pure_flag (p : Bool) : (probOutput (pure p : ProbComp Bool) true).toReal =
    flag (p = true) := by cases p <;> simp [flag]

theorem swapE {α β : Type} [Fintype α] [Fintype β]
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

theorem gap (hk : ww ≤ width ℓ) (r : Tape) (σ : Order d k)
    (F : extBits → System k → Bool) :
    |actual k hk r σ F - random k hk r d F| =
      LearningWithErrors.realAdvantage (binary d M (narrow ℓ)) (experiment k hk r σ F) := by
  let K := fun s (X : Big) ↦ (pure (F (disclose k σ s) (expandRows k hk r X)) : ProbComp Bool)
  have hr := Prefix.realWith σ (narrow ℓ) K (fun _ _ ↦ by
    simp only [K,disclose,Equiv.symm_apply_apply])
  have hu := Prefix.uniformWith σ (narrow ℓ) K
  rw [show experiment k hk r σ F = Prefix.padWith σ K from rfl,
    advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl hr,probOutput_congr rfl hu,PartialSearch.event,PartialSearch.event]
  apply congrArg abs
  congr 1
  · simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,actual]
    apply congrArg (expectation _)
    funext s
    rw [swapE]
    apply congrArg (expectation _)
    funext e
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    simp only [K,pure_flag]
    exact Fintype.expect_equiv Recycle.rows.symm _ _ (fun _ ↦ rfl)
  simp only [random,K,pure_flag,disclose,Equiv.symm_apply_apply,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
