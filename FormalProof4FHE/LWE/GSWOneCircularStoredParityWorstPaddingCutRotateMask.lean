import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateEnergy

/-! # Reindexing one public high mask coefficient -/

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


def maskUnit (l : Edge k) (i : Fin N) : Z →+ (High) where
  toFun t := Pi.single l (Pi.single i t)
  map_zero' := by simp
  map_add' x y := by simp [Pi.single_add]

def pulse (l : Edge k) (i : Fin N) : Z →+ (PairRows) where
  toFun t := (0, fun r ↦ (maskUnit k l i t r,0))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def frame (h : ShortRows k u) (s : Secret k) (c : Edge k → Z) (B : High) : PairRows :=
  (h, fun r ↦ (B r,dotProduct (binaryEmbed s) (B r) + c r))

theorem mask_dot (l : Edge k) (i : Fin N) (s : Secret k) (t : Z) (r : Edge k) :
    dotProduct (binaryEmbed s) (maskUnit k l i t r) =
      (Pi.single l (if s i then t else 0) : Edge k → Z) r := by
  by_cases hr : r = l
  · subst r
    cases hi : s i <;> simp [maskUnit,dotProduct_single,binaryEmbed,hi]
  simp [maskUnit,hr,Pi.single_eq_of_ne]

omit [NeZero u] in
theorem frame_pulse (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (B : High) (l : Edge k) (i : Fin N) (t : Z) :
    frame k h s c B + pulse k l i t =
      frame k h s (c - Pi.single l (if s i then t else 0)) (B + maskUnit k l i t) := by
  apply Prod.ext
  · exact add_zero _
  funext r
  apply Prod.ext
  · rfl
  change dotProduct (binaryEmbed s) (B r) + c r + (0 : Z) =
    dotProduct (binaryEmbed s) (B r + maskUnit k l i t r) +
      (c r - (Pi.single l (if s i then t else 0) : Edge k → Z) r)
  rw [dotProduct_add,mask_dot]
  abel

noncomputable def frameMean (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (F : Scores) := 𝔼 B : High, F (frame k h s c B)

omit [NeZero u] in
theorem pulse_mean (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (l : Edge k) (i : Fin N) (t : Z) (F : Scores) :
    frameMean k h s c (fun X ↦ F (X + pulse k l i t)) =
      frameMean k h s (c - Pi.single l (if s i then t else 0)) F := by
  unfold frameMean
  apply Fintype.expect_equiv (Equiv.addRight (maskUnit k l i t))
  intro B
  exact congrArg F (frame_pulse k h s c B l i t)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
