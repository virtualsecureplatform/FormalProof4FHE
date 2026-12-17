import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankBinary

/-! # Response parities and the exact point selected by the decoder -/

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
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur

open ProbeSpan (form plus)

noncomputable def boolShift (z : Prediction.Bits n) : Fin n → Z :=
  fun i ↦ if z i then 1 else 0

noncomputable def cubeOutput (g : (Tr) → Secret k) (a : Layout k n) (X : Tr)
    (z : Prediction.Bits n) :=
  maskOff k a.U (g (move k a (-boolShift k z) X))

theorem cube_self (g : (Tr) → Secret k) (U : Finset (Fin N)) (Y : Tr) :
    ∃ z, cubeOutput k g (canonical k U) (adjusted k U (g Y) Y) z = maskOff k U (g Y) := by
  obtain ⟨t,ht⟩ := offset_bits k (canonical k U) (g Y)
  let z := fun i ↦ Eigen.flag (t i)
  have he : boolShift k z = liftBits k t := by
    funext i
    simp [boolShift,z,Eigen.flag,liftBits,ite_not]
  refine ⟨z,?_⟩
  unfold cubeOutput adjusted
  rw [he,ht,← move_add,add_neg_cancel,move_zero]
  rfl

def deficient (U : Finset (Fin N)) (F : Prediction.Bits n → Secret k) :=
  ∃ u r, form u (maskOff k U r) = true ∧ ∀ z, form u (F z) = false

def rareAt (F : Prediction.Bits n → Secret k) (y : Secret k) (a : ℕ) :=
  ∃ u, form u y = true ∧ (a:ℝ) * Degree.mass (fun z ↦ form u (F z)) < 1

noncomputable def membership (g : (Tr) → Secret k) (a : Layout k n)
    (L : Fin m → Prediction.Bits n) (s : Secret k) (X : Tr) :=
  ProbeSpan.member (cubeOutput k g a X ∘ L) s

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
