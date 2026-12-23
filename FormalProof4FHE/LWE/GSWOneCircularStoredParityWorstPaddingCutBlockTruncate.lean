import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockSecurity

/-! # Truncating carries on a restricted set of rows -/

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


def supportedSecret (s : Secret k) := ∀ i, ¬inBlock k i → s i = false

noncomputable def keepRows (A : PairMasks) : PairMasks :=
  (fun j i ↦ if onBlock k j ∧ inBlock k i then A.1 j i else 0,
   fun j i ↦ if onBlock k j ∧ inBlock k i then A.2 j i else 0)

noncomputable def keepError (e : Edge k → ℤ) (j : Edge k) :=
  if onBlock k j then e j else 0

omit [NeZero u] in
theorem keep_confined (A : PairMasks) (s : Secret k) (hs : supportedSecret k s)
    (e : Edge k → ℤ) : confined k (keepRows k A) s (keepError k e) := by
  refine ⟨hs,fun j hj ↦ ?_,fun j i hi ↦ ?_⟩
  · simp [keepRows,keepError,hj]
    exact ⟨rfl,rfl⟩
  simp [keepRows,hi]

theorem block_coarse_exact (d b : ℕ) (hd : 0 < d) (A : PairMasks)
    (s : Secret k) (hs : supportedSecret k s)
    (e : Edge k → ℤ) (he : ∀ j, (e j).natAbs ≤ b)
    (ha : ¬carryBorder k (N*d+b) A s) :
    coarseView k d (keepRows k A) s (keepError k e) =
      carryView k (keepRows k A) s (keepError k e) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : onBlock k j
  · let X : PairMasks := ((keepRows k A).1,(keepRows k A).2)
    have hp : plainSum k (X.1 j) s = plainSum k (A.1 j) s := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : inBlock k i
      · simp [X,keepRows,hj,hi]
      simp [hs i hi]
    have hc : coarseSum k d (X.1 j) s = coarseSum k d (A.1 j) s := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : inBlock k i
      · simp [X,keepRows,hj,hi]
      simp [hs i hi]
    have hh := coarse_exact k d b hd (A.1,X.2) s e he ha
    change (coarseView k d X s (keepError k e)).2 j = (carryView k X s (keepError k e)).2 j
    simp only [coarseView,carryView,hp,hc,keepError,ite_eq_left hj]
    exact congrFun (congrArg Prod.snd hh) j
  simp [coarseView,carryView,keepRows,keepError,hj,plainSum,coarseSum]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
