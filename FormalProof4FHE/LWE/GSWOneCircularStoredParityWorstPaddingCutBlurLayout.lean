import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreSparse

/-! # One shared high mask displacement per hidden right endpoint -/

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


structure Layout (m : ℕ) where
  U : Finset (Fin N)
  slot : ↥U ↪ Fin m

noncomputable def canonical (U : Finset (Fin N)) : Layout k U.card :=
  ⟨U,(Fintype.equivFinOfCardEq (Fintype.card_coe U)).toEmbedding⟩

noncomputable def secretOffset (a : Layout k m) (s : Secret k) : Vec :=
  Function.extend a.slot (fun i ↦ if s i.val then (1 : Z) else 0) (fun _ ↦ 0)

theorem offset_on (a : Layout k m) (s : Secret k) (i : ↥a.U) :
    secretOffset k a s (a.slot i) = if s i.val then 1 else 0 :=
  a.slot.injective.extend_apply _ _ _

theorem offset_bound (a : Layout k m) (s : Secret k) (i : Fin m) :
    (mag (secretOffset k a s i)).natAbs ≤ 1 := by
  have hz : (mag (0 : Z)).natAbs ≤ 1 := by
    simpa using (centeredRepr_natCast_natAbs_le (q := D) 0).trans (by decide : 0 ≤ 1)
  have ho : (mag (1 : Z)).natAbs ≤ 1 := by
    simpa using centeredRepr_natCast_natAbs_le (q := D) 1
  by_cases h : ∃ j, a.slot j = i
  · obtain ⟨j,rfl⟩ := h
    rw [offset_on]
    split <;> assumption
  simpa [secretOffset,Function.extend,h] using hz

noncomputable def displacement (a : Layout k m) (z : Vec) : High :=
  fun l ↦ if h : insidePair k a.U l then
    Pi.single l.val.1 (z (a.slot ⟨l.val.2,h.2⟩)) else 0

noncomputable def move (a : Layout k m) (z : Vec) (X : PairRows) : PairRows :=
  (X.1,fun l ↦ ((X.2 l).1 + displacement k a z l,(X.2 l).2))

noncomputable def table (a : Layout k m) (z : Vec) (e : Secret k) : Rows :=
  fun l ↦ if h : insidePair k a.U l then
    (Pi.single l.val.1 (z (a.slot ⟨l.val.2,h.2⟩)),0)
    else graphTable k a.U (fun _ ↦ true) e l

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
