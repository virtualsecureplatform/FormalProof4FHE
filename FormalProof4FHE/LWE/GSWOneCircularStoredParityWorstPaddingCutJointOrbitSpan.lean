import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitHidden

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

def boundary (v : Offset) := v ∉ H ∧ v+v ∈ H

theorem last_digit (hk : 1 ≤ k) (hn : v ∉ H) :
    ∃ i < upperLength k, boundary k H (scaledOffset k v (2^i)) := by
  let a := fun i : ℕ ↦ scaledOffset k v (2^i)
  have hz : a 0 = v := by funext j; simp [a,scaledOffset]
  have hr : radixSize k = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have ht : a (upperLength k) = 0 := by
    have he := congrArg (Nat.cast : ℕ → Z) hr.symm
    rw [Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_self] at he
    funext j
    simp only [a,scaledOffset,he,zero_mul,Pi.zero_apply]
  by_contra! h
  have hu (i : ℕ) (hi' : i ≤ upperLength k) : a i ∉ H := by
    induction i with
    | zero => rwa [hz]
    | succ i ih =>
      have he : a (i+1) = a i + a i := by
        funext j
        simp only [a,scaledOffset,Pi.add_apply,pow_succ]
        ring
      rw [he]
      exact fun hx ↦ h i hi' ⟨ih (by omega),hx⟩
  exact hu _ le_rfl (ht.symm ▸ H.zero_mem)

theorem span (p : Pairing k) (t : MatrixZ)
    (h : ∀ j : Index, j.1 < j.2 → pulse k p j 1 ∈ H) :
    shift k p t ∈ H := by
  let L : (MatrixZ) →+ (Offset) :=
    { toFun := shift k p
      map_zero' := zero k p
      map_add' := add k p }
  have he : t = ∑ j, (t j).val • (Pi.single j (1:Z) : MatrixZ) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [nsmul_eq_mul]
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    simp
  change L t ∈ H
  rw [he,map_sum]
  apply H.sum_mem
  intro j _
  rw [map_nsmul]
  apply H.nsmul_mem
  change pulse k p j 1 ∈ H
  by_cases hj : j.1 < j.2
  · exact h j hj
  rw [unused_cell k p j hj]
  exact H.zero_mem

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
