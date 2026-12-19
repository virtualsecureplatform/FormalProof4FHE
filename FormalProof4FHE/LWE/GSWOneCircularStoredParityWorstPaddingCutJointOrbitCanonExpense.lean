import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonWitness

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
def factor : ℕ := 16 * (17^2 * (2*9^5))

theorem region_square (hk : 9 ≤ k) :
    widthOfRegion k * (widthOfRegion k - 1) ≤ (17^2 * (2*9^5)) * N := by
  have hl : widthOfRegion k ≤ 17 * Amplify.dim k := by
    have := Blur.Binary.dim_lower k
    unfold widthOfRegion
    omega
  calc
    _ ≤ (17 * Amplify.dim k)^2 := by rw [pow_two]; exact Nat.mul_le_mul hl (by omega)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul_left _ (Amplify.linear k hk)

theorem expense (hk : 9 ≤ k) (hn : 2 ≤ N) (m b : ℕ) (hc : factor * b ≤ m*N) :
    2 * pairs (widthOfRegion k) * (b : ℝ) ≤ pairs N * ((m:ℝ)/4) := by
  let L : ℕ := 17^2 * (2*9^5)
  have hx : 16 * (widthOfRegion k * (widthOfRegion k - 1)) * b ≤
      2 * (N*(N-1)) * m := by
    calc
      _ ≤ 16 * (L * N) * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (region_square k hk))
      _ = N * (factor*b) := by unfold factor L; ring
      _ ≤ N * (m*N) := Nat.mul_le_mul_left _ hc
      _ = N * N * m := by ring
      _ ≤ N * (2*(N-1)) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have he : 16 * pairs (widthOfRegion k) * (b:ℝ) ≤ 2 * pairs N * (m:ℝ) := by
    unfold pairs
    exact_mod_cast hx
  linarith only [he]

variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Finset (Fin (dimension k)))

def Cheap (X : Tr) := ∃ C, Certifies k G S X C ∧ factor * (∑ i ∈ S, (C i).card) ≤ S.card*N

theorem light_of_cheap (hk : 9 ≤ k) (hn : 2 ≤ N) (X : Tr) (hc : Cheap k G S X) :
    Light k G S ((S.card:ℝ)/4) X := by
  obtain ⟨C,ha,hb⟩ := hc
  refine ⟨multiplicity k S C,?_,?_,change_count k G S X C ha⟩
  · intro j
    exact Finset.sum_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  rw [total]
  exact expense k hk hn _ _ hb

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
