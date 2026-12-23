import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateProduct

/-! # A simultaneous score transformation from affine rows to genuine rows -/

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


local notation "High" => ShortMasks k D
local notation "Scores" => (PairRows) → ℝ


noncomputable def rotateAll (F : Scores) : Scores :=
  rotateList k (Finset.univ : Finset (Edge k)).toList F

omit [NeZero u] in
theorem rotate_all_mean (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (F : Scores) :
    frameMean k h s c (rotateAll k F) =
      frameMean k h s (c + productBit k s) F := by
  unfold rotateAll
  rw [rotate_list_mean k _ (Finset.nodup_toList _)]
  have he : listProducts k Finset.univ.toList s = productBit k s := by
    funext l
    simp [listProducts]
  rw [he]

def coarseBase (d : ℕ) (A : ShortMasks k u) (s : Secret k) (r : Edge k) : Z :=
  ((coarseSum k d (A r) s / (u:ℤ) : ℤ) : Z)

omit [NeZero u] in
theorem coarse_frame (d : ℕ) (A : ShortMasks k u) (B : High) (s : Secret k)
    (e : Edge k → ℤ) :
    coarseView k d (A,B) s e =
      frame k (carryView k (A,0) s e).1 s (coarseBase k d A s + productBit k s) B := by
  apply Prod.ext
  · rfl
  funext r
  apply Prod.ext
  · rfl
  cases ha : s r.val.1 <;> cases hb : s r.val.2 <;>
    simp [coarseView,frame,coarseBase,plain_sum_dot,productBit,binaryEmbed,ha,hb,add_assoc,add_comm]

omit [NeZero u] in
theorem delete_frame (d : ℕ) (A : ShortMasks k u) (B : High) (s : Secret k)
    (e : Edge k → ℤ) :
    deletePair k s (coarseView k d (A,B) s e) =
      frame k (carryView k (A,0) s e).1 s (coarseBase k d A s) B := by
  rw [coarse_frame]
  simp [deletePair,frame,← add_assoc]

theorem rotate_exact (d : ℕ) (s : Secret k) (e : Edge k → ℤ) (F : Scores) :
    (𝔼 A : PairMasks, rotateAll k F (deletePair k s (coarseView k d A s e))) =
      𝔼 A : PairMasks, F (coarseView k d A s e) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro A _
  simp only [delete_frame]
  simp only [coarse_frame]
  exact rotate_all_mean k (carryView k (A,0) s e).1 s (coarseBase k d A s) F

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
