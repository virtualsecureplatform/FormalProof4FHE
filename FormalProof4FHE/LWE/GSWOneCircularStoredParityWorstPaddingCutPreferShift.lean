import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteCriterion

/-! # Scores on a genuine transcript and a candidate secret -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


noncomputable def actual (F : Input) :=
  𝔼 A : ShortMasks k (carryMod k) × High, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      F s (coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x))

noncomputable def signal (v : Voter k n) (s : Secret k) (Y : Tr) :=
  let a := canonical k v.U
  ballot k v s (move k a (secretOffset k a s) Y)

def Exterior (U : Finset (Fin N)) (π : Equiv.Perm (Secret k)) :=
  (∀ s i, i ∈ U → π s i = s i) ∧
  ∀ s, maskOff k U (π s) = π (maskOff k U s)

theorem exterior_offset (a : Layout k m) (π : Equiv.Perm (Secret k)) (h : Exterior k a.U π)
    (s : Secret k) : secretOffset k a (π s) = secretOffset k a s := by
  have he : (fun i : ↥a.U ↦ if π s i.val then (1 : Z) else 0) =
      (fun i : ↥a.U ↦ if s i.val then (1 : Z) else 0) := by
    funext i
    rw [h.1 s _ i.property]
  unfold secretOffset
  rw [he]

theorem signal_mean (v : Voter k n) (π : Equiv.Perm (Secret k)) (h : Exterior k v.U π) :
    actual k (fun s ↦ signal k v (π s)) =
      outerCoarse k v.U (fun t _ ↦ table k (canonical k v.U) 0 t)
        (fun t ↦ v.G (π t)) (coarseUnit k) (rootRadius k) := by
  unfold actual outerCoarse
  rw [Finset.expect_comm,Finset.expect_comm
    (s := (Finset.univ : Finset (ShortMasks k (carryMod k) × High)))]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm
    (s := (Finset.univ : Finset (ShortMasks k (carryMod k) × High)))]
  apply Finset.expect_congr rfl
  intro x _
  simp only [signal,ballot,h.2,exterior_offset k (canonical k v.U) π h]
  simpa only [add_zero] using! actual_mean k (canonical k v.U) s 0 (coarseUnit k)
    (integerBox k (rootRadius k) x)
    (fun X : Tr ↦ flag (v.G (π (maskOff k v.U s)) X = true))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
