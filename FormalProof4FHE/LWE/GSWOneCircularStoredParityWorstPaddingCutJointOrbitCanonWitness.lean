import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonGenuine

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

def Certifies (X : Tr) (C : Fin N → Finset (Edge k)) :=
  ∀ i ∈ S, ∀ a : Offset, (∀ j ∈ C i, a j = 0) → G (upperTranslate k X a) i = G X i

noncomputable def multiplicity (C : Fin N → Finset (Edge k)) (j : Edge k) :=
  ∑ i ∈ S, flag (j ∈ C i)

theorem total (C : Fin N → Finset (Edge k)) :
    ∑ j, multiplicity k S C j = ((↑(∑ i ∈ S, (C i).card) : ℝ)) := by
  unfold multiplicity
  rw [Finset.sum_comm,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_subset (Finset.subset_univ (C i)) (fun j _ hj ↦ by simp [flag,hj])]
  simpa using Finset.sum_congr (s₁ := C i) (f := fun j ↦ flag (j ∈ C i))
    (g := fun _ ↦ (1:ℝ)) rfl (fun j hj ↦ by simp [flag,hj])

theorem change_count (X : Tr) (C : Fin N → Finset (Edge k)) (hc : Certifies k G S X C)
    (V : Vertices) (a : Offset) (ha : Supported k V a) (t : Secret k) :
    (hitCount k S t (G X) : ℝ) ≤
      hitCount k S t (G (upperTranslate k X a)) + loadOn k (multiplicity k S C) V := by
  simp only [hitCount,Nat.cast_sum,loadOn,multiplicity,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi'
  have hn (j : Edge k) (_ : j ∈ Finset.univ) :
      0 ≤ flag (j ∈ C i) * flag (j.val ∈ V.offDiag) := by
    unfold flag
    split_ifs <;> norm_num
  by_cases h : ∀ j ∈ C i, a j = 0
  · rw [hc i hi' a h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  push Not at h
  obtain ⟨j,hj,hv⟩ := h
  have he : j.val ∈ V.offDiag := by_contra fun e ↦ hv (ha j e)
  have hl := Finset.single_le_sum hn (Finset.mem_univ j)
  simp only [flag,ite_eq_left hj,ite_eq_left he,one_mul] at hl
  refine le_trans ?_ (le_add_of_nonneg_of_le (by positivity) hl)
  split <;> norm_num

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
