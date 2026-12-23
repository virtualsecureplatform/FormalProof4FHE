import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCompleteRange

/-! # Selecting all public rows within a quartic block -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


def blockHalf (i : ℕ) := (i+1)^4
def inBlock (i : Fin N) := i.val < 2*blockHalf k
def onBlock (j : Edge k) := inBlock k j.val.1 ∧ inBlock k j.val.2
def across (j : Edge k) := j.val.1.val < blockHalf k ∧
  blockHalf k ≤ j.val.2.val ∧ j.val.2.val < 2*blockHalf k

theorem block_fits : (k+1)*(2*blockHalf k) = N := by
  rw [dim_formula,blockHalf]
  ring

theorem block_picks (hk : 3 ≤ k) :
    ∃ p : Picks k, ∀ j, across k (p j) := by
  let n := blockHalf k
  have hn : 2*n ≤ N := by
    rw [← block_fits]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hr : publicSamples k ≤ n*n := by
    unfold publicSamples GSWQuadraticPreimageParameters.growth
    rw [dim_formula]
    unfold n blockHalf scale
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  let pair : Fin n × Fin n → Edge k := fun z ↦
    ⟨(⟨z.1.val,by omega⟩,⟨n+z.2.val,by omega⟩),by change z.1.val < n + z.2.val; omega⟩
  have hp : Function.Injective pair := by
    intro x y h
    have h₁ := congrArg (fun p : Edge k ↦ p.val.1.val) h
    have h₂ := congrArg (fun p : Edge k ↦ p.val.2.val) h
    exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel (show n+x.2.val = n+y.2.val from h₂)))
  let e := (Fin.castLEEmb hr).trans finProdFinEquiv.symm.toEmbedding
  refine ⟨e.trans ⟨pair,hp⟩,fun j ↦ ?_⟩
  change (e j).1.val < n ∧ n ≤ n+(e j).2.val ∧ n+(e j).2.val < 2*n
  omega

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
