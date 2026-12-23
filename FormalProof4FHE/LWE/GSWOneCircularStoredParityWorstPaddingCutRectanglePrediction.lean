import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleQuery

/-! # Exact prediction probability on the original coarse transcript -/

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

variable {n m : ℕ}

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

def readout (f : (PairRows) → Bool) (c v : Offset) (i : Fin N) (a : Bool) (X : PairRows) : Bool :=
  f (changeUpper k (fun _ ↦ query k c v i a) X) == a

noncomputable def success (g : (PairRows) → Bool) (d b : ℕ) (i : Fin N) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (coarseView k d A s (integerBox k b x)) = s i)

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)
variable (c v : Edge k → ZMod (radixSize k)) (i : Fin (dimension k))

theorem response (a : Bool) :
    success k (readout k f c v i a) d b i =
      𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
        flag ((f (upperTranslate k (coarseView k d A s (integerBox k b x))
          (if s i = a then c else c + v)) == a) = s i) := by
  unfold success readout
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (planShift k (fun _ ↦ query k c v i a) s (integerBox k b x))
  intro A
  rw [← simulate,answer]

theorem prediction_identity :
    success k (readout k f c v i true) d b i + success k (readout k f c v i false) d b i =
      1 + (value k f d b c - value k f d b (c+v)) := by
  have he (a x y : Bool) :
      flag (((if a = true then x else y) == true) = a) +
      flag (((if a = false then x else y) == false) = a) =
      1 + (flag (x = true) - flag (y = true)) := by
    cases a <;> cases x <;> cases y <;> norm_num [flag]
  simp only [response,← Finset.expect_add_distrib]
  unfold value
  simp only [← Finset.expect_sub_distrib]
  have ht (s : Secret k) (X : PairRows) (a : Bool) :
      f (upperTranslate k X (if s i = a then c else c+v)) =
        if s i = a then f (upperTranslate k X c) else f (upperTranslate k X (c+v)) := by
    split <;> rfl
  simp only [ht,he,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
