import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonAverage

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
variable (H K : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

def recode (A : (Tr) → (Tr)) (c : K) (X : Tr) :=
  G (upperTranslate k (A X) c.val)

theorem preserve (A : (Tr) → (Tr)) (ha : SectionMap k K A) :
    avg (H ⊔ K) (shifted k G) 0 =
      𝔼 c : K, avg H (shifted k (recode k K G A c)) 0 := by
  rw [join_avg]
  unfold avg
  rw [Finset.expect_comm (s := Finset.univ (α := K)) (t := Finset.univ (α := H))]
  apply Finset.expect_congr rfl
  intro h _
  unfold shifted win
  simp only [add_zero]
  rw [Finset.expect_comm,Finset.expect_comm (s := Finset.univ (α := K))]
  apply Finset.expect_congr rfl
  intro y _
  rw [Finset.expect_comm,Finset.expect_comm (s := Finset.univ (α := K))]
  apply Finset.expect_congr rfl
  intro B _
  let X := coarseView k (coarseUnit k) (y.1,B) y.2.1 (integerBox k (rootRadius k) y.2.2)
  obtain ⟨a,hm,he⟩ := ha.1 (upperTranslate k X h.val)
  symm
  apply Fintype.expect_equiv (Equiv.addLeft (⟨a,hm⟩ : K))
  intro c
  change flag (G (upperTranslate k (A (upperTranslate k X h.val)) c.val) = y.2.1) =
    flag (G (upperTranslate k X (a + c.val + h.val)) = y.2.1)
  rw [he,twice,twice,add_comm h.val]

theorem choose (A : (Tr) → (Tr)) (ha : SectionMap k K A) :
    ∃ c : K, avg (H ⊔ K) (shifted k G) 0 ≤ avg H (shifted k (recode k K G A c)) 0 := by
  rw [preserve k H K G A ha]
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ
    (fun b ↦ avg H (shifted k (recode k K G A b)) 0) Finset.univ_nonempty
  refine ⟨c,?_⟩
  simpa using Finset.expect_le_expect hc

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
