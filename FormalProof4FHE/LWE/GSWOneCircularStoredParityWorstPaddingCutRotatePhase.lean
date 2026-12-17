import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateMask

/-! # Averaging a high mask entry selects the zero endpoint bit -/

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


omit [NeZero u] in
theorem frame_project (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (l : Edge k) (i : Fin N) (F : Scores) :
    frameMean k h s c (Rotation.project (pulse k l i) F) =
      𝔼 t : Z, frameMean k h s (c - Pi.single l (if s i then t else 0)) F := by
  unfold frameMean Rotation.project
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro t _
  exact pulse_mean k h s c l i t F

omit [NeZero u] in
theorem frame_project_false (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (l : Edge k) (i : Fin N) (hi : s i = false) (F : Scores) :
    frameMean k h s c (Rotation.project (pulse k l i) F) = frameMean k h s c F := by
  rw [frame_project]
  simp [hi]

omit [NeZero u] in
theorem frame_project_true (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (l : Edge k) (i : Fin N) (hi : s i = true) (z : Z) (F : Scores) :
    frameMean k h s (c - Pi.single l z) (Rotation.project (pulse k l i) F) =
      frameMean k h s c (Rotation.project (pulse k l i) F) := by
  rw [frame_project,frame_project]
  apply Fintype.expect_equiv (Equiv.addLeft z)
  intro t
  simp only [hi,ite_true,show Equiv.addLeft z t = z + t from rfl,Pi.single_add,sub_sub]

noncomputable def rotateRow (l : Edge k) (z : Z) (F : Scores) : Scores :=
  Rotation.move (pulse k l l.val.2) (pulse k l l.val.1 (-z)) F

omit [NeZero u] in
theorem rotate_mean (h : ShortRows k u) (s : Secret k) (c : Edge k → Z)
    (l : Edge k) (z : Z) (F : Scores) :
    frameMean k h s c (rotateRow k l z F) =
      frameMean k h s (c + Pi.single l (z * productBit k s l)) F := by
  let P := Rotation.project (pulse k l l.val.2) F
  let y := pulse k (u := u) l l.val.1 (-z)
  have ht : frameMean k h s c (rotateRow k l z F) =
      frameMean k h s c P + (frameMean k h s c (fun X ↦ F (X+y)) -
        frameMean k h s c (fun X ↦ P (X+y))) := by
    simp only [rotateRow,Rotation.move,frameMean,Finset.expect_add_distrib,
      Finset.expect_sub_distrib,P,y]
  rw [ht]
  unfold y P
  rw [pulse_mean,pulse_mean]
  cases hi : s l.val.2 with
  | false =>
    rw [frame_project_false k h s _ l _ hi,frame_project_false k h s _ l _ hi]
    simp [productBit,binaryEmbed,hi]
  | true =>
    rw [frame_project_true k h s c l _ hi]
    cases hx : s l.val.1 <;> simp [productBit,binaryEmbed,hi,hx,Pi.single_neg]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
