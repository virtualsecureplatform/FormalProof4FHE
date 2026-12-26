import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonMenu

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
variable (p : Pairing k) (c : Edge k → ZMod (radixSize k))
variable (g : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

variable {m : ℕ} (B : Fin m → ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Fin m → Finset (Fin (dimension k)))

noncomputable def paired (F : Secret k → (Tr) → (Tr) → ℝ) :=
  𝔼 s : Secret k, 𝔼 r : Tape, 𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      let X := coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x)
      F s X (upperTranslate k X (shift k p (draw k r) + c))

theorem marginal :
    paired k p c (fun s X _ ↦ flag (g X = s)) = win k g := by
  unfold paired win Sample
  simp only [Finset.expect_const Finset.univ_nonempty,← Finset.univ_product_univ,Finset.expect_product]
  conv_lhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]

noncomputable def jointException :=
  paired k p c (fun s X Y ↦ flag (g X = s ∧
    ∃ j, atypical k (S j).card (hitCount k (S j) (g X) (B j Y))))

theorem conditional_le :
    jointException k p c g B S ≤ exception k p c B S := by
  unfold jointException exception paired observe
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro r _
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro x _
  simp only [flag]
  split
  next he =>
    obtain ⟨hg,j,hj⟩ := he
    rw [hg] at hj
    exact le_of_eq (ite_eq_left (Exists.intro j hj)).symm
  split <;> norm_num

noncomputable def conditionalRate := jointException k p c g B S / win k g

attribute [local irreducible] win jointException exception

theorem small_rate (r l ε : ℝ) (hr : 0 < r) (hl : 0 ≤ l) (hw : 1 < l * win k g)
    (hs : l*r*ε < 1) (he : exception k p c B S ≤ ε) :
    conditionalRate k p c g B S < 1/r := by
  have hp := pos_of_mul_pos_right (lt_trans zero_lt_one hw) hl
  rw [conditionalRate,div_lt_div_iff₀ hp hr,one_mul,mul_comm]
  rw [mul_assoc] at hs
  exact (mul_le_mul_of_nonneg_left ((conditional_le k p c g B S).trans he) hr.le).trans_lt
    (lt_of_mul_lt_mul_left (hs.trans hw) hl)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
