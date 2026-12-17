import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowGenuine

/-! # A shared vertex guess fixes every product touching a matching vertex -/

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


def vertexModel (t : Secret k) (w : Fin (N+1)) : LabelModel k :=
  if w.val = 0 then ⟨0,0⟩ else
    ⟨-productBit k t, fun a j ↦
      (if a = j.val.1 then binaryEmbed t j.val.2 else 0) +
      (if a = j.val.2 then binaryEmbed t j.val.1 else 0)⟩

def vertexRows (A : Coefficients k) (s : Secret k) (e : NoiseT) (t : Secret k) :=
  labelledRows k A s e ((vertexModel k t (layerIndex k s)).eval k s)

theorem vertex_eval (t s : Secret k) (j : Edge k) :
    (vertexModel k t (layerIndex k s)).eval k s j =
      if (layerIndex k s).val = 0 then productBit k s j else
        -productBit k t j + (binaryEmbed s j.val.1 * binaryEmbed t j.val.2 +
          binaryEmbed s j.val.2 * binaryEmbed t j.val.1) := by
  by_cases h : (layerIndex k s).val = 0
  · have hs : s j.val.1 = false := by
      have hu : (if s j.val.1 then 1 else 0) ≤ (layerIndex k s).val :=
        Finset.single_le_sum (f := fun i ↦ if s i then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j.val.1)
      cases ha : s j.val.1 <;> simp_all
    simp [vertexModel,h,LabelModel.eval,linearLabels,productBit,binaryEmbed,hs]
  simp only [vertexModel,h,ite_false,LabelModel.eval,Pi.add_apply,Pi.neg_apply,linearLabels,
    Finset.sum_apply]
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

def vertexStep (s : Secret k) (j : Edge k) : Z :=
  if s j.val.1 = s j.val.2 then -1 else 1

theorem vertex_change (A : Coefficients k) (s : Secret k) (e : NoiseT) (t : Secret k)
    (j : Edge k) :
    vertexRows k A s e t j = equations k A s e j ∨
      ((layerIndex k s).val ≠ 0 ∧ t j.val.1 ≠ s j.val.1 ∧ t j.val.2 ≠ s j.val.2 ∧
        (vertexRows k A s e t j).2 =
          (equations k A s e j).2 + embedDigit k (vertexStep k s j)) := by
  simp only [vertexRows,labelledRows,equations,vertex_eval]
  by_cases h : (layerIndex k s).val = 0
  · simp [h]
  cases ha : s j.val.1 <;> cases hb : s j.val.2 <;>
    cases hc : t j.val.1 <;> cases hd : t j.val.2 <;>
    simp [h,ha,hb,hc,hd,productBit,binaryEmbed,vertexStep] <;> right <;> abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
