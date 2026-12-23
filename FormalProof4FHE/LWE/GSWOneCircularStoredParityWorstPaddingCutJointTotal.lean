import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointScores

/-! # Shared sample bound for every bit -/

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
local notation "PairMasks" => ShortMasks k u × (ShortMasks k D × Z)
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

namespace Joint

variable {ι β : Type} [AddCommGroup β] [Fintype β] [Fintype ι] [Nonempty ι]
variable (P : Pattern k ι β) (v : Edge k → ZMod (radixSize k))

variable {l : ℕ} [NeZero l]

noncomputable def cost (ι : Type) [Fintype ι] (l : ℕ) : ℝ :=
  (N:ℝ) * (6 / (l:ℝ) + 3 * (1 / (Fintype.card ι:ℝ)))

theorem joint (F : Fin N → (ShortMasks k D × Z) → ℝ)
    (hf : ∀ i x, F i x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 w, 𝔼 A, 𝔼 r : Fin l → β × Z,
      ∑ i, (delta (column k P v i) (score k P v (F i) w r) A)^2) ≤ cost k ι l := by
  simp only [Finset.expect_sum_comm]
  have he : cost k ι l = ∑ _i : Fin N, (6 / (l:ℝ) + 3 * (1 / (Fintype.card ι:ℝ))) := by
    simp [cost,mul_add]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans (b := 𝔼 w, 𝔼 A,
    (6 / (l:ℝ) + 3 * (delta (column k P v i) (line (motion k P v w) (F i)) A)^2)) ?_ ?_
  · exact Finset.expect_le_expect fun w _ ↦ Finset.expect_le_expect fun A _ ↦
      estimate k P v (F i) (hf i) w _ _
  simp only [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (movement k P v (F i) (hf i) i) (by norm_num))

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
