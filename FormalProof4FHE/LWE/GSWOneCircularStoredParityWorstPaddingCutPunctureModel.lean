import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorFamily

/-! # Removing just the products inside a block and one more coordinate -/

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


def punctureSet (σ : Order d k) (p : Fin (N-d)) :=
  insert (σ (.inr p)) (inside k σ)

def punctureLabels (σ : Order d k) (p : Fin (N-d)) (s : Secret k) (j : Edge k) : Z :=
  if j.val.1 ∈ punctureSet k σ p ∧ j.val.2 ∈ punctureSet k σ p then 0 else productBit k s j

def punctured (σ : Order d k) (p : Fin (N-d)) (A : Coefficients k) (s : Secret k) (e : NoiseT) :=
  labelledRows k A s e (punctureLabels k σ p s)

def knownPart (σ : Order d k) (p : Fin (N-d)) (b : extBits) : Secret k :=
  Restriction.join σ Bool ((fun _ ↦ false),Function.update b p false)

def knownModel (t : Secret k) : LabelModel k :=
  ⟨-productBit k t, fun a j ↦
    (if a = j.val.1 then binaryEmbed t j.val.2 else 0) +
    (if a = j.val.2 then binaryEmbed t j.val.1 else 0)⟩

theorem known_coordinate (σ : Order d k) (p : Fin (N-d)) (s : Secret k) (a : Fin N) :
    knownPart k σ p (disclose k σ s) a = if a ∈ punctureSet k σ p then false else s a := by
  obtain ⟨x,rfl⟩ := σ.surjective a
  cases x with
  | inl i => simp [knownPart,Restriction.join,punctureSet,inside]
  | inr i =>
    by_cases hi' : i = p
    · subst i
      simp [knownPart,Restriction.join,punctureSet]
    simp [knownPart,Restriction.join,punctureSet,inside,hi',disclose]

theorem known_eval (t s : Secret k) (j : Edge k) :
    (knownModel k t).eval k s j =
      -productBit k t j + (binaryEmbed s j.val.1 * binaryEmbed t j.val.2 +
        binaryEmbed s j.val.2 * binaryEmbed t j.val.1) := by
  simp only [knownModel,LabelModel.eval,Pi.add_apply,Pi.neg_apply,linearLabels,Finset.sum_apply]
  congr 1
  have he (a : Fin N) :
      (if s a then (fun l : Edge k ↦ (if a = l.val.1 then (binaryEmbed t l.val.2 : Z) else 0) +
        (if a = l.val.2 then binaryEmbed t l.val.1 else 0)) else 0) j =
      (if a = j.val.1 then binaryEmbed s j.val.1 * binaryEmbed t j.val.2 else 0) +
      (if a = j.val.2 then binaryEmbed s j.val.2 * binaryEmbed t j.val.1 else 0) := by
    by_cases h₁ : a = j.val.1
    · subst a
      cases ha : s j.val.1 <;> simp [binaryEmbed,ha,j.property.ne]
    by_cases h₂ : a = j.val.2
    · subst a
      cases ha : s j.val.2 <;> simp [binaryEmbed,ha,h₁]
    cases ha : s a <;> simp [h₁,h₂]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

theorem puncture_model (σ : Order d k) (p : Fin (N-d)) (s : Secret k) :
    (knownModel k (knownPart k σ p (disclose k σ s))).eval k s = punctureLabels k σ p s := by
  funext j
  rw [known_eval]
  by_cases ha : j.val.1 ∈ punctureSet k σ p <;>
    by_cases hb : j.val.2 ∈ punctureSet k σ p <;>
    simp [punctureLabels,productBit,binaryEmbed,known_coordinate,ha,hb] <;>
    cases h₁ : s j.val.1 <;> cases h₂ : s j.val.2 <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
