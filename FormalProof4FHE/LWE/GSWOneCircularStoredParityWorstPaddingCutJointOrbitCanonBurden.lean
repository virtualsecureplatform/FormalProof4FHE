import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonMany

open Filter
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

namespace Joint

namespace Orbit

namespace Canon
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Finset (Fin (dimension k)))

noncomputable def costlyWin :=
  genuine k (fun s X ↦ flag (G X = s ∧ Demanding k G S X ∧ Many k G S X))

theorem split_win (hs : 64*(k+1) ≤ S.card) :
    win k G = cheapSuccess k G S + costlyWin k G S := by
  have he (s : Secret k) (X : Tr) :
      flag (G X = s) = flag (G X = s ∧ ¬ Demanding k G S X) +
        flag (G X = s ∧ Demanding k G S X ∧ Many k G S X) := by
    by_cases hd : Demanding k G S X
    · simp [flag,hd,many_of_demanding k G S X hs hd]
    simp [flag,hd]
  unfold win Sample cheapSuccess costlyWin genuine
  simp only [← Finset.expect_add_distrib,← he,← Finset.univ_product_univ,Finset.expect_product]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]

theorem high_cost {y l h r ε : ℝ} (hy : 0 ≤ y) (hl : 0 ≤ l) (hh : 0 < h)
    (hw : h < y*l*win k G) (hi' : y ≤ h*r)
    (he : 2*r*l*ε < 1) (hc : cheapSuccess k G S ≤ ε) (hs : 64*(k+1) ≤ S.card) :
    h < 2*y*l*costlyWin k G S := by
  have hz : 0 ≤ ε := le_trans (b := cheapSuccess k G S) (by
    unfold cheapSuccess genuine
    exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ by simp only [flag]; split <;> norm_num) hc
  have ht := mul_le_mul_of_nonneg_right hi' (mul_nonneg hl hz)
  have hu := mul_le_mul_of_nonneg_left hc (mul_nonneg hy hl)
  have hv := mul_lt_mul_of_pos_left he hh
  rw [split_win k G S hs] at hw
  linarith only [ht,hu,hv,hw]

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
