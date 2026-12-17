import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitAverage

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

variable {α : Type} [AddCommGroup α] [Fintype α]
variable (H : AddSubgroup α) (F : α → ℝ)

def Sharp (n : ℕ) :=
  F 0 - 1/8 ≤ avg H F 0 ∧ ∀ v ∉ H, v+v ∈ H →
    1 / (4*((n:ℝ)+1)) ≤ avg H F 0 - avg H F v

theorem optimize (n : ℕ) (hsize : Fintype.card α ≤ 2^n) :
    ∃ H : AddSubgroup α, Sharp H F n := by
  let a := 8*((n:ℝ)+1)
  have hp : 0 < a := by unfold a; positivity
  let rank := fun K : AddSubgroup α ↦ Nat.log 2 (Fintype.card K)
  let g := fun K : AddSubgroup α ↦ a * avg K F 0 + rank K
  obtain ⟨K,_,hk⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨K,?_,?_⟩
  · have he : avg (⊥ : AddSubgroup α) F 0 = F 0 := by
      unfold avg
      have hz (h : (⊥ : AddSubgroup α)) : h.val = 0 := h.property
      simp only [hz,add_zero,Finset.expect_const Finset.univ_nonempty]
    have hb := hk ⊥ (Finset.mem_univ _)
    unfold g at hb
    rw [he] at hb
    have ht : rank K ≤ n := by
      exact (Nat.log_mono_right ((Fintype.card_le_of_injective (fun x : K ↦ x.val)
        Subtype.val_injective).trans hsize)).trans_eq (Nat.log_pow Nat.one_lt_two n)
    apply le_of_mul_le_mul_left _ hp
    have hx : a/8 = (n:ℝ)+1 := by unfold a; ring
    linarith [show (rank K:ℝ) ≤ n from Nat.cast_le.mpr ht,Nat.cast_nonneg (α := ℝ) (rank ⊥)]
  intro v hn hd
  obtain ⟨hc,he⟩ := double K F v hd hn
  have hr : rank (extend K v hd) = rank K + 1 := by
    unfold rank
    rw [hc,mul_comm,Nat.log_mul_base Nat.one_lt_two Fintype.card_ne_zero]
  have hu := hk (extend K v hd) (Finset.mem_univ _)
  unfold g at hu
  rw [hr,Nat.cast_add,Nat.cast_one] at hu
  rw [div_le_iff₀ (by positivity)]
  unfold a at hu
  linarith only [hu,congrArg (fun x : ℝ ↦ ((n:ℝ)+1)*x) he]

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
