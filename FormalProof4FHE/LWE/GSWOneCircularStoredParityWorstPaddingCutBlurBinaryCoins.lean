import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotLinear

/-! # Reindexing uniform binary shifts by their disagreements with the secret -/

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




namespace Blur.Binary

local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

variable (a : Layout k m) (U : Finset (Fin (dimension k)))

def flip (s : Secret k) : Equiv.Perm (Secret k) where
  toFun t i := s i ^^ t i
  invFun t i := s i ^^ t i
  left_inv t := by funext i; change (s i ^^ (s i ^^ t i)) = t i; cases s i <;> cases t i <;> rfl
  right_inv t := by funext i; change (s i ^^ (s i ^^ t i)) = t i; cases s i <;> cases t i <;> rfl

theorem reindex (s : Secret k) (F : Secret k → ℝ) :
    (𝔼 z, F z) = 𝔼 t, F (flip k s t) :=
  (Fintype.expect_equiv (flip k s) _ F (fun _ ↦ rfl)).symm

def aligned (t : Secret k) := a.U.filter (fun i ↦ t i = false)

noncomputable def correction (t e : Secret k) : Vec :=
  secretOffset k a (flip k e t) - secretOffset k a e

theorem correction_eq (s t : Secret k) (h : U ⊆ aligned k a t) :
    secretOffset k a s + correction k a t (maskOff k U s) = secretOffset k a (flip k s t) := by
  funext i
  by_cases hi' : ∃ j, a.slot j = i
  · obtain ⟨j,rfl⟩ := hi'
    simp only [correction,Pi.add_apply,Pi.sub_apply,offset_on]
    by_cases hj : j.val ∈ U
    · have ht := (Finset.mem_filter.mp (h hj)).2
      simp [flip,ht]
    simp [maskOff,hj,flip]
  simp [correction,secretOffset,Function.extend,hi']

theorem exterior (s t : Secret k) (h : U ⊆ aligned k a t) :
    maskOff k a.U (maskOff k U s) = maskOff k a.U s := by
  funext i
  by_cases hi' : i ∈ U
  · simp [maskOff,(Finset.mem_filter.mp (h hi')).1]
  simp [maskOff,hi']

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
