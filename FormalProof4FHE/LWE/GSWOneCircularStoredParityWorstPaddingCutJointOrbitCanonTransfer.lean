import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonReader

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

def Reliable (P : Polynomial ℕ) :=
  (∀ i, Builds Src {fun X ↦ G X i} (P.eval k)) ∧
  (∀ X, ∀ a ∈ K, G (upperTranslate k X a) = G X) ∧
  avg (H ⊔ K) (shifted k G) 0 = avg H (shifted k G) 0 ∧
  (Fintype.card H : ℝ) < (Fintype.card (H ⊔ K : AddSubgroup (Offset)) : ℝ) *
    ((lossFactor.eval k : ℕ):ℝ) * avg H (shifted k G) 0

attribute [local irreducible] avg shifted win

theorem transfer (hk : 1 ≤ k) (P : Polynomial ℕ)
    (hg : ∀ i, Builds Src {fun X ↦ G X i} (P.eval k))
    (hs : 1 < ((lossFactor.eval k : ℕ):ℝ) * avg H (shifted k G) 0) :
    ∃ B, Reliable k H K B (budgetOf P) ∧
      avg (H ⊔ K) (shifted k G) 0 ≤ avg H (shifted k B) 0 := by
  obtain ⟨A,ha,hw⟩ := normalize k K hk
  obtain ⟨c,hc⟩ := choose k H K G A ha
  let B := recode k K G A c
  have hb (X : Tr) (a : Offset) (hm : a ∈ K) : B (upperTranslate k X a) = B X := by
    unfold B recode
    rw [ha.2 X a hm]
  refine ⟨B,⟨fun i ↦ compose k hk A hw c.val P _ (hg i),hb,?_,?_⟩,hc⟩
  · rw [join_avg]
    unfold avg
    apply Finset.expect_congr rfl
    intro h _
    have he (b : K) : shifted k B (b.val + h.val) = shifted k B h.val := by
      rw [add_comm]
      simp only [shifted,← twice,hb _ _ b.property]
    simp [he]
  have hn (x) : 0 ≤ shifted k G x := by
    unfold shifted win
    exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      by unfold flag; split <;> norm_num
  have hr := retain H K (shifted k G) hn
  have hp : 0 < (Fintype.card H : ℝ) := by positivity
  have ht := mul_lt_mul_of_pos_left hs hp
  rw [mul_one,mul_left_comm] at ht
  refine ht.trans_le ?_
  rw [mul_assoc, mul_left_comm (Fintype.card (H ⊔ K : AddSubgroup (Offset)) : ℝ)]
  exact mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
    (by positivity)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
