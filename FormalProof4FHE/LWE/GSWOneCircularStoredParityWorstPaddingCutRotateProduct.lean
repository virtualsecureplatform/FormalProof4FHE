import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotatePhase

/-! # Simultaneous rotations of a list of products -/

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


noncomputable def rotateList (ls : List (Edge k)) (F : Scores) : Scores :=
  ls.foldr (fun l G ↦ rotateRow k l 1 G) F

def listProducts (ls : List (Edge k)) (s : Secret k) (r : Edge k) : Z :=
  if r ∈ ls then productBit k s r else 0

theorem listProducts_cons (l : Edge k) (ls : List (Edge k)) (hl : l ∉ ls) (s : Secret k) :
    listProducts k (l :: ls) s = Pi.single l (productBit k s l) + listProducts k ls s := by
  funext r
  by_cases h : r = l
  · subst r
    simp [listProducts,hl]
  simp [listProducts,h,Pi.single_eq_of_ne]

omit [NeZero u] in
theorem rotate_list_mean (ls : List (Edge k)) (hls : ls.Nodup)
    (h : ShortRows k u) (s : Secret k) (c : Edge k → Z) (F : Scores) :
    frameMean k h s c (rotateList k ls F) =
      frameMean k h s (c + listProducts k ls s) F := by
  induction ls generalizing c with
  | nil =>
    have he : listProducts k [] s = 0 := by funext r; simp [listProducts]
    rw [he,add_zero]
    rfl
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := List.nodup_cons.mp hls
    change frameMean k h s c (rotateRow k l 1 (rotateList k ls F)) = _
    rw [rotate_mean,one_mul,ih ht,add_assoc,listProducts_cons k l ls hl]

theorem rotate_list_square (ls : List (Edge k)) (F : Scores) :
    (𝔼 X, (rotateList k ls F X)^2) = 𝔼 X, (F X)^2 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    unfold rotateList
    rw [List.foldr_cons,rotateRow,Rotation.move_square]
    exact ih

theorem rotate_list_uniform (ls : List (Edge k)) (F : Scores) :
    (𝔼 X, rotateList k ls F X) = 𝔼 X, F X := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    unfold rotateList
    rw [List.foldr_cons,rotateRow,Rotation.move_mean]
    exact ih

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
