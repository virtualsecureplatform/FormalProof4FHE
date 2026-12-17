import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitSeeds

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

variable (H : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (v : Edge k → ZMod (radixSize k)) (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

theorem no_hint (m : ℕ) (z : Seeds k m) (g : Fin m → Bool) (X : Tr) (c : Offset) :
    readers k m v c z.1 f z.2 g X =
      readers k m v 0 z.1 f z.2 g (upperTranslate k X c) := by
  simp only [readers,candidate,observed,changeUpper,plan,translate,upperTranslate,
    Pi.zero_apply,zero_add,add_assoc]

noncomputable def shifted (G : (Tr) → Secret k) (c : Offset) :=
  win k (fun X ↦ G (upperTranslate k X c))

theorem select (m : ℕ) (z : Seeds k m) :
    ∃ g, avg H (rateAt k v f (coarseUnit k) (rootRadius k) m z) 0 ≤
      ((2^m:ℕ):ℝ) * avg H (shifted k (readers k m v 0 z.1 f z.2 g)) 0 := by
  let G := readers k m v 0 z.1 f z.2
  let massOf := fun g ↦ avg H (shifted k (G g)) 0
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ massOf Finset.univ_nonempty
  refine ⟨g,le_trans (b := ∑ i, massOf i) ?_ ?_⟩
  · unfold massOf avg shifted win rateAt recovery hit
    simp only [← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro h _
    apply Finset.expect_le_expect
    intro y _
    apply Finset.expect_le_expect
    intro A _
    unfold flag
    split
    next he =>
      obtain ⟨i,hi'⟩ := he
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ i))
      rw [ite_eq_left ((no_hint k v f m z i _ _).symm.trans hi')]
    exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
  change _ ≤ _ * massOf g
  simpa [Fintype.card_fun] using Finset.sum_le_sum hg

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
