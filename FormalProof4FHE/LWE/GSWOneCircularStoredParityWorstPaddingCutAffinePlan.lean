import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineBare

/-! # Affine hints chosen from the entire low transcript -/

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

abbrev LowPlan (u : ℕ) := ShortRows k u → ShortRows k D

def changeUpper (P : LowPlan k u) (X : PairRows) : PairRows :=
  (X.1,fun j ↦ ((X.2 j).1 + (P X.1 j).1, (X.2 j).2 + (P X.1 j).2))

def planValue (P : LowPlan k u) (L : ShortRows k u) (s : Secret k) (j : Edge k) : Z :=
  (P L j).2 - dotProduct (binaryEmbed s) (P L j).1

def respond (P : LowPlan k u) (s : Secret k) (X : PairRows) : PairRows :=
  (X.1,fun j ↦ ((X.2 j).1,(X.2 j).2 + planValue k P X.1 s j))

def planShift (P : LowPlan k u) (s : Secret k) (e : Edge k → ℤ) :
    (PairMasks) ≃ (PairMasks) where
  toFun A := (A.1, fun j ↦ A.2 j + (P (bareView k A s e).1 j).1)
  invFun A := (A.1, fun j ↦ A.2 j - (P (bareView k A s e).1 j).1)
  left_inv A := by simp [bareView,carryView]
  right_inv A := by simp [bareView,carryView]

omit [NeZero u] in
theorem plan_simulate (P : LowPlan k u) (A : PairMasks) (s : Secret k) (e : Edge k → ℤ) :
    respond k P s (bareView k (planShift k P s e A) s e) =
      changeUpper k P (bareView k A s e) := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  have hl : (bareView k (planShift k P s e A) s e).1 = (bareView k A s e).1 := rfl
  have hh : (planShift k P s e A).2 j = A.2 j + (P (bareView k A s e).1 j).1 := rfl
  simp only [respond,changeUpper,planValue,hl]
  simp only [bareView,Int.cast_add,plain_sum_dot,
    show (planShift k P s e A).1 = A.1 from rfl]
  rw [hh,dotProduct_add]
  unfold bareView
  abel

noncomputable def planHit (P : LowPlan k u) (g : (PairRows) → Secret k) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (respond k P s (bareView k A s (integerBox k b x))) = s)

theorem plan_hit_eq (P : LowPlan k u) (g : (PairRows) → Secret k) (b : ℕ) :
    planHit k P g b = bareHit k (g ∘ changeUpper k P) b := by
  unfold planHit bareHit
  rw [Finset.expect_comm,Finset.expect_comm (f := fun A s ↦
    𝔼 x, flag ((g ∘ changeUpper k P) (bareView k A s (integerBox k b x)) = s))]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  symm
  apply Fintype.expect_equiv (planShift k P s (integerBox k b x))
  intro A
  simp only [plan_simulate,Function.comp_apply]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
