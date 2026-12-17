import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitMix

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
variable (v : Edge k → ZMod (radixSize k))
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

abbrev Seeds (m : ℕ) := (Fin N → Fin m → Bool) × (Fin (2^m) → (Fin m → Z) × Z)

noncomputable def rateAt (m : ℕ) (z : Seeds k m) (c : Offset) :=
  recovery k (parity k m) v c 2 z.1 f (parityMenu k m) d b z.2

theorem sample (m : ℕ) (c : Offset) (ε : ℝ) (hε : 0 < ε) :
    ε * (mean k v c 2 f d b 0 - mean k v c 2 f d b 1 -
      𝔼 z, rateAt k v f d b m z c) ≤ ε^2 + cost k (Fin m → Bool) (2^m) := by
  have he := Finset.expect_le Finset.univ_nonempty
    (fun (y : Sample k u b) _ ↦ conditional k (parity k m) v c 2 f (l := 2^m)
      (parityMenu k m) (parity_covers k m) y.2.1 d y.1 (integerBox k b y.2.2) ε hε)
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_sub_distrib,
    ← mean_eq,← mean_eq] at he
  unfold rateAt recovery
  conv_lhs =>
    rhs
    rhs
    rw [Finset.expect_comm]
    arg 2
    ext y
    rw [Finset.expect_comm]
    arg 2
    ext A
    rw [← Finset.univ_product_univ,Finset.expect_product]
  exact he

theorem fix_seed (m : ℕ) (hd : v+v ∈ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, ε * (avg H (value k f d b) 0 - avg H (value k f d b) v -
        avg H (rateAt k v f d b m z) 0) ≤ ε^2 + cost k (Fin m → Bool) (2^m) := by
  have he := Finset.expect_le Finset.univ_nonempty
    (fun (h : H) _ ↦ sample k v f d b m h.val ε hε)
  have hz : scaledOffset k v 0 = 0 := by funext j; simp [scaledOffset]
  have ho : scaledOffset k v 1 = v := by funext j; simp [scaledOffset]
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_sub_distrib,
    mixed k H v f d b hd,mixed k H v f d b hd,hz,ho,Finset.expect_comm] at he
  obtain ⟨z,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ avg H (rateAt k v f d b m z) 0) Finset.univ_nonempty
  refine ⟨z,le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hε.le) he⟩
  simpa only [avg,add_zero] using Finset.expect_le Finset.univ_nonempty hx

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
