import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleRestriction

/-! # Separating a complete subpacking from the other translations -/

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


def merge (S : Cells) (x y : Tape) : Tape := fun j ↦ if j ∈ S then y j else x j

theorem fresh (S : Cells) (g : (Tape) → ℝ) :
    (𝔼 x, 𝔼 y, g (merge k S x y)) = 𝔼 x, g x := by
  let swap := fun z : (Tape) × (Tape) ↦ (merge k S z.1 z.2,merge k S z.2 z.1)
  have hs : Function.Involutive swap := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext j <;> by_cases h : j ∈ S <;> simp [swap,merge,h]
  have he := Fintype.expect_equiv hs.toPerm (fun z ↦ g (merge k S z.1 z.2))
    (fun z ↦ g z.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he


variable (p : Pairing k) (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

noncomputable def progress (S : Cells) (c : Offset) :=
  𝔼 r : Tape, value k f d b (shift k p (retain k S (draw k r)) + c)

theorem full (c : Offset) :
    (𝔼 r : Tape, value k f d b (shift k p (draw k r) + c)) =
      rate k p c (fun _ ↦ f) d b := by
  unfold value rate probe
  conv_lhs => arg 2; ext r; rw [Finset.expect_comm]
  rw [Finset.expect_comm]

theorem start : progress k p f d b ∅ 0 = 1 - genuineReject k f d b := by
  have he (t : MatrixZ) : retain k ∅ t = 0 := by funext i; simp [retain]
  simp only [progress,he,zero,add_zero,origin,Finset.expect_const Finset.univ_nonempty]

theorem decompose (B : Vertices) (h : B ⊆ p.left) (S : Cells) (hb : B ×ˢ B ⊆ S) :
    progress k p f d b S 0 =
      𝔼 x : Tape, rate k (sub k p B h) (shift k p (retain k (S \ (B ×ˢ B)) (draw k x)))
        (fun _ ↦ f) d b := by
  unfold progress
  rw [← fresh k (B ×ˢ B)]
  apply Finset.expect_congr rfl
  intro x _
  rw [← full]
  apply Finset.expect_congr rfl
  intro y _
  have ht : retain k S (draw k (merge k (B ×ˢ B) x y)) =
      retain k (B ×ˢ B) (draw k y) + retain k (S \ (B ×ˢ B)) (draw k x) := by
    funext j
    by_cases hj : j ∈ B ×ˢ B
    · simp only [retain,draw,merge,ite_true,ite_eq_left (hb hj),Pi.add_apply,
        Finset.mem_sdiff,hj,not_true_eq_false,and_false,ite_false,add_zero]
    simp only [retain,draw,merge,ite_false,Pi.add_apply,Finset.mem_sdiff,hj,
      not_false_eq_true,and_true,zero_add]
  rw [ht,add,restrict_shift k p B h,add_zero]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
