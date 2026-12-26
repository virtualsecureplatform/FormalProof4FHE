import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitParameters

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

abbrev widthOfList := labels k (N*N)

attribute [local irreducible] avg rateAt value shifted

theorem hidden (hs : Sharp H (value k f (coarseUnit k) (rootRadius k)) (bits k))
    (hn : v ∉ H) (hd : v+v ∈ H) :
    ∃ z : Seeds k (widthOfList k), ∃ g,
      1 < ((lossFactor.eval k : ℕ):ℝ) *
        avg H (shifted k (readers k (widthOfList k) v 0 z.1 f z.2 g)) 0 := by
  let ε := 1 / (denominator k (N*N):ℝ)
  have he : 0 < ε := by
    have := limit_pos (N*N)
    unfold ε denominator
    positivity
  have hx := (sufficient k).trans_le (hs.2 v hn hd)
  obtain ⟨z,hz⟩ := fix_seed k H v f (coarseUnit k) (rootRadius k) (widthOfList k) hd ε he
  have hh : ε < avg H (rateAt k v f (coarseUnit k) (rootRadius k) (widthOfList k) z) 0 := by
    apply lt_of_mul_lt_mul_left _ he.le
    have ha : cost k (Fin (widthOfList k) → Bool) (2^widthOfList k) ≤ ε^2 := adequate k _
    linarith only [ha,hz,mul_lt_mul_of_pos_left hx he]
  obtain ⟨g,hg⟩ := select k H v f (widthOfList k) z
  refine ⟨z,g,?_⟩
  have hp : 0 < (denominator k (N*N):ℝ) := by
    have := limit_pos (N*N)
    unfold denominator
    positivity
  have hu := (div_lt_iff₀ hp).mp (hh.trans_le hg)
  rw [mul_comm,← mul_assoc] at hu
  rw [lossFactor,Polynomial.eval_mul,Nat.cast_mul]
  refine hu.trans_le ?_
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.mul_le_mul (divisor_le k (N*N) le_rfl) (length_le k (N*N) le_rfl)
  unfold avg shifted win
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
