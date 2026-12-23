import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyProject

/-! # Statistical losses for the uniform branch and the real masks -/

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

variable (hw : (width k - cutoff k)+(width k - cutoff k) ≤ width ℓ)

noncomputable def fullLoss (k ℓ : ℕ) := Recycle.cost (count ℓ + count ℓ)
  (Fintype.card (Edge k)) (Fintype.card (Recycle.Col (modulus ℓ) (dimension k)))

noncomputable def maskLoss (k ℓ : ℕ) := Recycle.cost (count ℓ + count ℓ)
  (Fintype.card (Edge k)) (Fintype.card (Recycle.Vec (modulus ℓ) (dimension k)))

theorem uniform_bound (P : System k → Prop) :
    |(𝔼 X : Big, 𝔼 c : Tape, flag (P (expandRows k hw c X))) -
      (𝔼 Y, flag (P Y))| ≤ fullLoss k ℓ := by
  have h := hash_mean (r := M) (fun Y ↦ P (columns k hw Y))
  rw [← uniform_image (columns k hw) (columns_onto k hw) (fun Y ↦ flag (P Y))]
  have he (X : Recycle.Table Col M) (c : Tape) :
      columns k hw (Recycle.mix X c) = expandRows k hw c (Recycle.pack X) :=
    congrArg (project k hw) (Recycle.pack_mix X c)
  simp_rw [he] at h
  rw [Fintype.expect_equiv Recycle.pack.symm (fun X : Big ↦ 𝔼 c : Tape, flag (P (expandRows k hw c X)))
    (fun X ↦ 𝔼 c : Tape, flag (P (expandRows k hw c (Recycle.pack X)))) (by intro X; simp)]
  exact h

theorem mask_bound (P : Coefficients k → Prop) :
    |(𝔼 A : Recycle.Table Vec M, 𝔼 c : Tape, flag (P (masks k hw (Recycle.mix A c)))) -
      (𝔼 B, flag (P B))| ≤ maskLoss k ℓ := by
  rw [← uniform_image (masks k hw) (masks_onto k hw) (fun B ↦ flag (P B))]
  exact hash_mean (r := M) (fun Y ↦ P (masks k hw Y))

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
