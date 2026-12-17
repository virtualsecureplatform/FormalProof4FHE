import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryAbsolute

/-! # Turning on one group of high mask entries at a time -/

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

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

def bits (S : Finset (Fin N)) (z : Secret k) : Secret k :=
  fun i ↦ if i ∈ S then z i else false

noncomputable def value (z : Secret k) :=
  𝔼 s, trial k a (fun _ ↦ f) d b s z

noncomputable def progress (S : Finset (Fin N)) :=
  𝔼 z, value k a f d b (bits k S z)

omit [NeZero u] in
theorem off (X : PairRows) (z : Secret k) :
    perturb k a (bits k ∅ z) X = X := by
  refine Prod.ext rfl ?_
  funext l
  rw [action]
  simp [bits]

omit [NeZero u] in
theorem full (X : PairRows) (z : Secret k) :
    perturb k a (bits k a.U z) X = perturb k a z X := by
  refine Prod.ext rfl ?_
  funext l
  rw [action,action]
  by_cases h : insidePair k a.U l
  · simp [h,bits,h.2]
  simp [h]

theorem start :
    progress k a f d b ∅ = 1 - genuineReject k f d b := by
  rw [← yes_eq]
  simp only [progress,value,trial,off,Finset.expect_const Finset.univ_nonempty,genuineYes]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _

theorem finish :
    progress k a f d b a.U = rate k a (fun _ ↦ f) d b := by
  simp only [progress,value,trial,full,rate]
  exact Finset.expect_comm _ _ _

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
