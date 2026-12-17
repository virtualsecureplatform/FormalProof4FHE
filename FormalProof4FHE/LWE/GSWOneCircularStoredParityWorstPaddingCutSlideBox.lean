import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinObstruction

/-! # A public box of high-body offsets absorbs the genuine products -/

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

local notation "Offsets" => Edge k → ℕ

def offsetTable (z : Offsets) : ShortRows k D := fun j ↦ (0,(z j : Z))

def slide (z : Offsets) : (PairRows) → (PairRows) :=
  changeUpper k (fun _ ↦ offsetTable k z)

def slideEmbed (r : ℕ) (s : Secret k) (x : Edge k → Fin (2*r+1)) :
    Edge k → Fin (2*(r+1)+1) :=
  fun j ↦ ⟨(x j).val + (productPattern k s j).toNat, by
    have := (x j).isLt
    cases productPattern k s j <;> simp <;> omega⟩

theorem slideEmbed_injective (r : ℕ) (s : Secret k) : Function.Injective (slideEmbed k r s) := by
  intro x y h
  funext j
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h j)))

omit [NeZero u] in
theorem slideEmbed_slide (r : ℕ) (s : Secret k) (x : Edge k → Fin (2*r+1)) (X : PairRows) :
    slide k (fun j ↦ (x j).val) X =
      respond k (fun _ ↦ offsetTable k (fun j ↦ (slideEmbed k r s x j).val)) s
        (deletePair k s X) := by
  apply Prod.ext
  · rfl
  funext j
  cases ha : s j.val.1 <;> cases hb : s j.val.2 <;>
    simp [slide,changeUpper,offsetTable,respond,planValue,slideEmbed,deletePair,
      productBit,binaryEmbed,productPattern,ha,hb]

omit [NeZero u] in
theorem offset_dominate (r : ℕ) (hr : 2*E₀ ≤ r) (s : Secret k)
    (X : PairRows) (f : (PairRows) → Bool) :
    (𝔼 x : Edge k → Fin (2*r+1), flag (f (slide k (fun j ↦ (x j).val) X) = true)) ≤
    2 * 𝔼 y : Edge k → Fin (2*(r+1)+1), flag (f
      (respond k (fun _ ↦ offsetTable k (fun j ↦ (y j).val)) s (deletePair k s X)) = true) := by
  let F := fun y : Edge k → Fin (2*(r+1)+1) ↦ flag (f
    (respond k (fun _ ↦ offsetTable k (fun j ↦ (y j).val)) s (deletePair k s X)) = true)
  have hf (y) : 0 ≤ F y := by unfold F flag; split <;> norm_num
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (slideEmbed k r s))) (f := F) (fun y _ _ ↦ hf y)
  rw [Finset.sum_image (slideEmbed_injective k r s).injOn] at hs
  have hc : (Fintype.card (Edge k → Fin (2*(r+1)+1)) : ℝ) ≤
      2 * (Fintype.card (Edge k → Fin (2*r+1)) : ℝ) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using
      IntervalCover.ratio (m := E₀) r 1 (by omega)
  simp only [slideEmbed_slide k r s,Fintype.expect_eq_sum_div_card]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul hs hc (by positivity) (Finset.sum_nonneg fun y _ ↦ hf y)).trans ?_
  unfold F
  exact le_of_eq (by ring)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
