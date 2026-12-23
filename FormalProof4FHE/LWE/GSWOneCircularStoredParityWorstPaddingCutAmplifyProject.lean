import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyHash

/-! # Projecting expanded masks and complete columns to the pair modulus -/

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

noncomputable def masks : Recycle.Table Vec E₀ →+ Coefficients k where
  toFun A j i := cross_trim k hw (A (slot j) i)
  map_zero' := by funext j i; exact map_zero (cross_trim k hw)
  map_add' A B := by funext j i; exact map_add (cross_trim k hw) _ _

theorem masks_onto : Function.Surjective (masks k hw) := by
  intro A
  refine ⟨fun t i ↦ ((A ((slot).symm t) i).val : R),?_⟩
  funext j i
  simp [masks]

noncomputable def project (X : Full) : System k :=
  fun j ↦ (fun i ↦ cross_trim k hw (X.1 i (slot j)),cross_trim k hw (X.2 (slot j)))

noncomputable def columns : Recycle.Table Col E₀ →+ System k where
  toFun X := project k hw (Recycle.pack X)
  map_zero' := by
    funext j
    refine Prod.ext ?_ (map_zero (cross_trim k hw))
    funext i
    exact map_zero (cross_trim k hw)
  map_add' X Y := by
    funext j
    refine Prod.ext ?_ (map_add (cross_trim k hw) _ _)
    funext i
    exact map_add (cross_trim k hw) _ _

theorem columns_onto : Function.Surjective (columns k hw) := by
  intro Y
  obtain ⟨A,hA⟩ := masks_onto k hw (fun j ↦ (Y j).1)
  refine ⟨fun t ↦ (A t,((Y ((slot).symm t)).2.val : R)),?_⟩
  funext j
  refine Prod.ext (congrFun hA j) ?_
  change cross_trim k hw ((Y ((slot).symm (slot j))).2.val : R) = _
  rw [Equiv.symm_apply_apply,map_natCast,ZMod.natCast_zmod_val]

noncomputable def expandRows (c : Tape) (X : Big) := project k hw (Recycle.recycle X c)

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
