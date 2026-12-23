import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchEquivalence

/-! # A single change of masks for all candidates in the matching experiment -/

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
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


omit [NeZero u] in
theorem move_add (a : Layout k m) (z w : Vec) (X : PairRows) :
    move k a (z + w) X = move k a w (move k a z X) := by
  refine Prod.ext rfl ?_
  funext l
  refine Prod.ext ?_ rfl
  funext i
  by_cases h : insidePair k a.U l
  · by_cases hi : i = l.val.1
    · simp [move,displacement,h,hi,add_assoc]
    simp [move,displacement,h,Pi.single_eq_of_ne hi]
  simp [move,displacement,h]

noncomputable def reindexDraw (a : Layout k m) (u b : ℕ) : Draw k u b ≃ Draw k u b where
  toFun x := ((x.1.1,x.1.2 + displacement k a (secretOffset k a x.2.1)),x.2)
  invFun x := ((x.1.1,x.1.2 - displacement k a (secretOffset k a x.2.1)),x.2)
  left_inv x := by simp
  right_inv x := by simp

noncomputable def affineRow (a : Layout k m) (d b : ℕ) (x : Draw k u b) :=
  respond k (fun _ ↦ table k a 0 (maskOff k a.U x.2.1)) x.2.1
    (deletePair k x.2.1 (coarseView k d x.1 x.2.1 (integerBox k b x.2.2)))

noncomputable def affineProbe (a : Layout k m) (f : (PairRows) → Bool) (d b : ℕ)
    (x y : Draw k u b) :=
  f (move k a (-secretOffset k a y.2.1) (affineRow k a d b x))

omit [NeZero u] in
theorem probe_eq (a : Layout k m) (f : (PairRows) → Bool) (d b : ℕ) (x y : Draw k u b) :
    probe k a f d b x y =
      affineProbe k a f d b (reindexDraw k a u b x) (reindexDraw k a u b y) := by
  rcases x with ⟨⟨A,B⟩,s,e⟩
  simp only [probe,move_add,affineProbe,affineRow,reindexDraw,Equiv.coe_fn_mk,delete_frame]
  rw [coarse_frame]
  have h := frame_eq k a s 0 (carryView k (A,0) s (integerBox k b e)).1
    (coarseBase k d A s) B
  rw [add_zero] at h
  rw [h]

private theorem mismatch_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (b : ℕ) (f g : α → α → Bool) (h : ∀ x y, f x y = g (e x) (e y)) :
    mismatch b f = mismatch b g := by
  unfold mismatch
  apply Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl (Fin b)) e)
  intro x
  simp only [h,Equiv.arrowCongr_apply,Equiv.refl_symm,Function.comp_apply,Equiv.refl_apply]

theorem affine_batch (a : Layout k m) (f : (Tr) → Bool) (b : ℕ) :
    errors k a f b =
      mismatch b (affineProbe k a f (coarseUnit k) (rootRadius k)) := by
  exact mismatch_equiv (reindexDraw k a (carryMod k) (rootRadius k)) b _ _
    (probe_eq k a f (coarseUnit k) (rootRadius k))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
