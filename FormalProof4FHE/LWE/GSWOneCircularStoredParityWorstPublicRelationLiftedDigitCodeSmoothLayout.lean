import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothLoss

/-! # Layouts with a random block and an arbitrary anchor -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)

open Disclosure.Selective
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback (Plan)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "A0" => Matrix (Fin N) (Fin (count k)) R
local notation "L" => Prediction.Bits k
local notation "S" => Prediction.Bits (reserve k)
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "noise" => ProbComp.sampleIID (count k) (fresh k)

def exposed := dimension k - (reserve k + 1)
def outside := exposed k - k
abbrev Known (i : ℕ) := Bool × Prediction.Bits (outside i)

structure Layout (i : ℕ) where
  order : Fin (dimension i) ≃ Fin (reserve i + 1) ⊕ Fin (exposed i)
  split : Fin (exposed i) ≃ Fin i ⊕ Fin (outside i)
  index : Fin (outside i)

variable (w : Layout k)

def pivotIndex := w.split.symm (.inr w.index)
def anchor := w.order.symm (.inr (pivotIndex k w))
def project (i : Fin k) := w.order.symm (.inr (w.split.symm (.inl i)))
def assign (y : Known k) (x : L) (i : Fin (exposed k)) :=
  Sum.elim x y.2 (w.split i)

theorem reserve_room : reserve k + 1 + k + 1 ≤ N := by
  have h := reserve_length k
  have hd : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hp : k+1 ≤ scale k ^ 5 :=
    Nat.le_self_pow (by decide : 5 ≠ 0) _
  omega

theorem choose_layout (j : Fin N) : ∃ w : Layout k, anchor k w = j := by
  have h := reserve_room k
  let a : Fin (outside k) := ⟨0,by unfold outside exposed; omega⟩
  let σ : Fin (exposed k) ≃ Fin k ⊕ Fin (outside k) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    unfold outside exposed
    omega)
  let π : Fin N ≃ Fin (reserve k+1) ⊕ Fin (exposed k) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    unfold exposed
    omega)
  let i := π.symm (.inr (σ.symm (.inr a)))
  refine ⟨⟨(Equiv.swap i j).trans π,σ,a⟩,?_⟩
  change (Equiv.swap i j).symm i = j
  simp

def reindex : (Known k × L × S) ≃ Secret k where
  toFun z := secretRows k (reserve k) w.order (assign k w z.1 z.2.1) z.1.1 z.2.2
  invFun t := ((t (w.order.symm (.inl 0)),
    fun i ↦ t (w.order.symm (.inr (w.split.symm (.inr i))))),
    fun i ↦ t (project k w i),fun i ↦ t (w.order.symm (.inl i.succ)))
  left_inv := by
    rintro ⟨⟨b,u⟩,x,s⟩
    ext <;> simp [secretRows,assign,project]
  right_inv := by
    intro t
    funext i
    obtain ⟨h,rfl⟩ := w.order.symm.surjective i
    cases h with
    | inl h => cases h using Fin.cases <;> simp [secretRows]
    | inr h =>
      obtain ⟨a,rfl⟩ := w.split.symm.surjective h
      cases a <;> simp [secretRows,assign,project]

theorem uniform_secret (F : Secret k → ℝ) :
    expectation ($ᵗ Secret k) F = expectation ($ᵗ Known k) fun y ↦
      expectation ($ᵗ L) fun x ↦ expectation ($ᵗ S) fun s ↦ F (reindex k w (y,x,s)) := by
  have h : expectation ($ᵗ (Known k × L × S)) (fun z ↦ F (reindex k w z)) =
      expectation ($ᵗ Secret k) F := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
      Fintype.card_congr (reindex k w)]
    exact congrArg (· / _) (Equiv.sum_comp (reindex k w) F)
  rw [← h,mean_product]
  simp only [mean_product]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
