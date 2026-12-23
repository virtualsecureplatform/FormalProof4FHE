import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointList

/-! # Whole-secret recovery for fixed low masks, secret and errors -/

open OracleComp Matrix Filter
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

variable {ι β : Type} [AddCommGroup β]
variable (P : Pattern k ι β) (v c : Edge k → ZMod (radixSize k)) (q₀ : ZMod (radixSize k))
variable (w : Fin (dimension k) → ι) (U : β → ZMod (radixSize k))

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) {l : ℕ}

variable [Fintype ι] [Nonempty ι] [Fintype β] [NeZero l] {γ : Type}
variable (M : γ → β → ZMod (radixSize k))

omit [NeZero u] in
theorem conditional (hm : Covers k P q₀ M)
    (s : Secret k) (d : ℕ) (L : ShortMasks k u) (e : Edge k → ℤ) (ε : ℝ) (hε : 0 < ε) :
    ε * ((𝔼 A, test k P v c q₀ f d L s e true A) -
      (𝔼 A, test k P v c q₀ f d L s e false A) -
      𝔼 A : ShortMasks k D, 𝔼 w, 𝔼 r : Fin l → β × Z,
        hit k P v c q₀ w f M r (coarseView k d (L,A) s e) s) ≤ ε^2 + cost k ι l := by
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hε.le)
    (decoding k P v (l := l) s (test k P v c q₀ f d L s e)
      (by intro a x; unfold test flag; split <;> constructor <;> norm_num) ε hε)
  rw [Finset.expect_comm]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le Finset.univ_nonempty
  intro t _
  exact Finset.expect_le_expect fun w _ ↦ covers_guess k P v c q₀ w f M hm s d L (A,t) e

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
