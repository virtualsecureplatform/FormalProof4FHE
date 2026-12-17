import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCoverCost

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

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

variable (H : AddSubgroup (Edge k → ZMod (radixSize k)))

theorem stable_value (hf : Stable k K f) (c a : Offset) (ha : a ∈ K) (d b : ℕ) :
    value k f d b (c+a) = value k f d b c := by
  simp only [value,← twice,hf _ a ha]

theorem force (hk : 1 ≤ k) (hf : Stable k K f) (d b n : ℕ)
    (hs : Sharp H (value k f d b) n) : K ≤ H := by
  intro a ha
  by_contra hn
  obtain ⟨i,_,ho,hd⟩ := last_digit k H a hk hn
  have he : scaledOffset k a (2^i) ∈ K := by
    have ht : scaledOffset k a (2^i) = (2^i:ℕ) • a := by
      funext j
      simp [scaledOffset,nsmul_eq_mul]
    rw [ht]
    exact K.nsmul_mem ha _
  have hu := hs.2 _ ho hd
  simp only [avg,stable_value k K f hf _ _ he,add_zero,sub_self] at hu
  exact not_le.mpr (by positivity) hu

theorem stable_reader (hf : Stable k K f) (v : Offset) (m : ℕ) (z : Seeds k m)
    (g : Fin m → Bool) (X : Tr) (a : Offset) (ha : a ∈ K) :
    readers k m v 0 z.1 f z.2 g (upperTranslate k X a) = readers k m v 0 z.1 f z.2 g X := by
  have he (Y : Rows) : f (changeUpper k (fun _ ↦ Y) (upperTranslate k X a)) =
      f (changeUpper k (fun _ ↦ Y) X) := by
    rw [← hf (changeUpper k (fun _ ↦ Y) X) a ha]
    simp only [changeUpper,upperTranslate,add_right_comm _ (a _) _]
  simp only [readers,candidate,observed,he]

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
