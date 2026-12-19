import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonDiscord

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
local notation "Perms" => Equiv.Perm (Fin N)

theorem place_two {i j a b : Fin N} (h : i ≠ j) (g : a ≠ b) :
    ∃ σ : Perms, σ i = a ∧ σ j = b := by
  let e := Equiv.swap i a
  have he : e i = a := Equiv.swap_apply_left _ _
  have hn : a ≠ e j := he ▸ e.injective.ne h
  refine ⟨e.trans (Equiv.swap (e j) b),?_,?_⟩
  · rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hn g]
  simp

def region (U : Vertices) (σ : Perms) := U.image σ.symm

theorem region_card (U : Vertices) (σ : Perms) : (region k U σ).card = U.card :=
  Finset.card_image_of_injective _ σ.symm.injective

theorem touched (U : Vertices) (i j : Fin N) (h : i ≠ j) :
    (↑(N*(N-1) : ℕ) : ℝ) *
      (𝔼 σ : Perms, flag ((i,j) ∈ (region k U σ).offDiag)) =
        (↑(U.card*(U.card-1) : ℕ) : ℝ) := by
  let A := (Finset.univ : Vertices).offDiag
  have he (x : Index) (hx : x ∈ A) :
      (𝔼 σ : Perms, flag ((i,j) ∈ (region k U σ).offDiag)) =
      𝔼 σ : Perms, flag (x ∈ (region k U σ).offDiag) := by
    obtain ⟨e,ha,hb⟩ := place_two k (Finset.mem_offDiag.mp hx).2.2 h
    apply Fintype.expect_equiv (Equiv.mulRight e)
    intro σ
    simp [region,Finset.mem_offDiag,← Equiv.eq_symm_apply,ha,hb,h,(Finset.mem_offDiag.mp hx).2.2]
  have hc : A.card = N*(N-1) := by simp [A,Finset.offDiag_card,Nat.mul_sub]
  rw [← hc,← nsmul_eq_mul,← Finset.sum_const]
  rw [Finset.sum_congr rfl he,← Finset.expect_sum_comm]
  have hv (σ : Perms) : A.filter (fun x ↦ x ∈ (region k U σ).offDiag) = (region k U σ).offDiag := by
    ext x
    simp [A,Finset.mem_offDiag]
  have hh (σ : Perms) : (∑ x ∈ A, flag (x ∈ (region k U σ).offDiag)) =
      (↑(U.card*(U.card-1) : ℕ) : ℝ) := by
    have hg := Finset.sum_filter (s := A) (fun x ↦ x ∈ (region k U σ).offDiag) (fun _ ↦ (1 : ℝ))
    rw [hv,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.offDiag_card,region_card] at hg
    rw [Nat.mul_sub,Nat.mul_one]
    refine Eq.trans (Finset.sum_congr rfl ?_) hg.symm
    intro j _
    by_cases hj : j ∈ (region k U σ).offDiag <;> simp [flag,hj]
  simp only [hh,Finset.expect_const Finset.univ_nonempty]

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
