import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyUniform

/-! # The expanded real batch has one common secret and bounded correlated noise -/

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

noncomputable def perturb (e : Err) (c : Tape) : NoiseT :=
  fun j ↦ cross_trim k hw (Recycle.mix e c (slot j))

theorem signal (s : Secret k) (A : Recycle.Table Vec M) (e : Err) (c : Tape) :
    expandRows k hw c (Recycle.encode (binaryEmbed s) A e) =
      basicRows k (masks k hw (Recycle.mix A c)) s (perturb k hw e c) := by
  rw [expandRows,Recycle.encode_mix]
  funext j
  refine Prod.ext rfl ?_
  change cross_trim k hw ((binaryEmbed s ᵥ* Recycle.rows (Recycle.mix A c) + Recycle.mix e c)
      (slot j)) = dotProduct (binaryEmbed s) (masks k hw (Recycle.mix A c) j) + _
  simp only [perturb,Pi.add_apply,map_add,vecMul,dotProduct,map_sum,map_mul,binaryEmbed]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [masks]
  rfl

def radius (ℓ : ℕ) := (count ℓ + count ℓ) * narrowPrecision ℓ

theorem perturb_bound (e : Err) (he : e ∈ support Thin) (c : Tape) :
    inBox k (radius ℓ) (perturb k hw e c) := by
  intro j
  exact (cross_trim_norm k hw _).trans (Recycle.mix_bound e (narrowPrecision ℓ)
    (fun i ↦ narrow_support_bound ℓ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)) c (slot j))

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
