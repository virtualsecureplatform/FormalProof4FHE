import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectanglePartial

/-! # A single balanced increment and its randomization -/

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
variable (p : Pairing k) (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

def pulse (j : Index) (z : Z) : Offset := shift k p (Pi.single j z)

theorem pulse_add (j : Index) (z : Z) :
    pulse k p j (z+1) = pulse k p j z + pulse k p j 1 := by
  unfold pulse
  rw [Pi.single_add,add]

noncomputable def curve (S : Cells) (j : Index) (z : Z) :=
  progress k p f d b S (pulse k p j z)

theorem curve_zero (S : Cells) (j : Index) :
    curve k p f d b S j 0 = progress k p f d b S 0 := by simp [curve,pulse,zero]

theorem insert_eq (S : Cells) (j : Index) (hj : j ∉ S) :
    progress k p f d b (insert j S) 0 = 𝔼 z, curve k p f d b S j (offset k z) := by
  unfold curve progress pulse
  rw [← slope_resample (fun r ↦ value k f d b (shift k p (retain k (insert j S) (draw k r)) + 0)) j,
    Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro r _
  have he : retain k (insert j S) (draw k (Function.update r j z)) =
      retain k S (draw k r) + (Pi.single j (offset k z) : MatrixZ) := by
    funext i
    by_cases hi' : i = j
    · subst i
      simp [retain,draw,hj]
    simp [retain,draw,hi']
  rw [he,add,add_zero]

theorem bounds (S : Cells) (j : Index) (z : Z) :
    0 ≤ curve k p f d b S j z ∧ curve k p f d b S j z ≤ 1 := by
  unfold curve progress
  constructor
  · exact Finset.expect_nonneg fun _ _ ↦ positive k f d b _
  unfold value
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  unfold flag
  split <;> norm_num

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
