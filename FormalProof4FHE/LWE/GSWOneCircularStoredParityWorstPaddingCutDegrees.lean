import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFoldMenu

/-! # Incident sums of all genuine products on a fixed weight layer -/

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


def edgeAt {A : Type} [Zero A] (x : Edge k → A) (i j : Fin N) :=
  if h : i < j then x ⟨(i,j),h⟩ else if h : j < i then x ⟨(j,i),h⟩ else 0

def degrees {A : Type} [AddCommMonoid A] : (Edge k → A) →+ (Fin N → A) where
  toFun x i := ∑ j, edgeAt k x i j
  map_zero' := by
    funext i
    apply Finset.sum_eq_zero
    intro j _
    unfold edgeAt
    split <;> simp
  map_add' x y := by
    funext i
    rw [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold edgeAt
    split_ifs <;> simp

theorem degree_apply {A : Type} [AddCommMonoid A] (x : Edge k → A) (i : Fin N) :
    degrees k x i = ∑ j, edgeAt k x i j := rfl

def layerIndex (s : Secret k) : Fin (N+1) :=
  ⟨weightSum k s (fun _ ↦ 1), Nat.lt_succ_of_le (by
    simpa using weight_sum_le k s (fun _ ↦ 1) (m := 1) (fun _ ↦ le_rfl))⟩

theorem layer_cast (s : Secret k) :
    ((layerIndex k s).val : Z) = ∑ i, binaryEmbed s i := by
  simp [layerIndex,weightSum,binaryEmbed]

theorem degree_product (s : Secret k) (i : Fin N) :
    degrees k (productBit k s) i =
      (((layerIndex k s).val : Z) - 1) * binaryEmbed s i := by
  rw [degree_apply,layer_cast,sub_mul,one_mul,Finset.sum_mul]
  have he (j : Fin N) : edgeAt k (productBit k s) i j =
      binaryEmbed s j * binaryEmbed s i - (if j = i then binaryEmbed s i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [edgeAt,h,h.ne',productBit,mul_comm]
    · subst j
      simp [edgeAt,binaryEmbed_idempotent]
    simp [edgeAt,h,h.ne,not_lt.mpr h.le,productBit]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

theorem degree_single (a b : Fin N) (h : a < b) (z : Z) (i : Fin N) :
    degrees k (Pi.single (⟨(a,b),h⟩ : Edge k) z) i =
      (if a = i then z else 0) + (if b = i then z else 0) := by
  rw [degree_apply]
  have he (j : Fin N) : edgeAt k (Pi.single (⟨(a,b),h⟩ : Edge k) z) i j =
      (if j = b then (if a = i then z else 0) else 0) +
      (if j = a then (if b = i then z else 0) else 0) := by
    simp only [edgeAt,Pi.single_apply,Subtype.mk.injEq,Prod.mk.injEq]
    have h1 : ¬b < a := not_lt.mpr h.le
    have h2 := h.ne
    grind
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
