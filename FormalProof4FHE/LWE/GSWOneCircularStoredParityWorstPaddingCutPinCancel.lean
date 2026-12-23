import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinNoise

/-! # An exact cancellation identity for decision tests -/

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

local notation "Pad" => Edge k → Fin N → Z
local notation "Pins" => Fin N → Bool

def offsetPlan (P : LowPlan k u) (Y : ShortRows k D) : LowPlan k u :=
  fun L j ↦ ((P L j).1 + (Y j).1, (P L j).2 + (Y j).2)

omit [NeZero u] in
theorem offset_respond (P : LowPlan k u) (p : Fin m → Fin N) (v : Fin m → Bool)
    (R : Edge k → Fin m → Z) (s : Secret k) (X : PairRows) :
    respond k (offsetPlan k P (pinRandom k p v R)) s X =
      upperTranslate k X (pinNoise k p v s R + planValue k P X.1 s) := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  simp only [respond,planValue,offsetPlan,pinRandom,upperTranslate,pinNoise,Pi.add_apply,
    dotProduct_add,pin_dot]
  abel

omit [NeZero u] in
theorem pin_cancel (P : LowPlan k u) (p : Fin m → Fin N) (v : Fin m → Bool)
    (s : Secret k) (X : PairRows) (F : (PairRows) → ℝ) :
    (𝔼 R, F (respond k (offsetPlan k P (pinRandom k p v R)) s X)) -
    (𝔼 R, F (respond k (fun _ ↦ pinRandom k p v R) s X)) =
      if v = readPins k p s then F (respond k P s X) - F X else 0 := by
  have he (R) : respond k (fun _ ↦ pinRandom k p v R) s X =
      upperTranslate k X (pinNoise k p v s R) := by
    simp only [respond,pinRandom,planValue,pin_dot,upperTranslate,pinNoise]
  simp only [offset_respond,he]
  by_cases hv : v = readPins k p s
  · subst v
    simp only [pin_noise_zero,zero_add,Finset.expect_const Finset.univ_nonempty,ite_true]
    simp [upperTranslate,respond]
  rw [ite_eq_right hv,sub_eq_zero]
  exact pin_noise_blind k p v s hv (planValue k P X.1 s) (F ∘ upperTranslate k X)

structure PinPartition (α : Type) (m : ℕ) where
  index : Secret k → α
  locations : α → Fin m → Fin N
  value : α → Fin m → Bool
  matches_iff : ∀ a s, value a = readPins k (locations a) s ↔ index s = a

variable {α : Type} [Fintype α]

omit [NeZero u] in
theorem pin_partition_sum (C : PinPartition k α m) (P : α → LowPlan k u)
    (s : Secret k) (X : PairRows) (F : (PairRows) → ℝ) :
    F (respond k (P (C.index s)) s X) - F X =
      ∑ a, ((𝔼 R, F (respond k (offsetPlan k (P a)
        (pinRandom k (C.locations a) (C.value a) R)) s X)) -
        𝔼 R, F (respond k (fun _ ↦ pinRandom k (C.locations a) (C.value a) R) s X)) := by
  simp only [pin_cancel,C.matches_iff]
  rw [Finset.sum_eq_single (C.index s)]
  · simp
  · intro a _ h
    simp [Ne.symm h]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
