import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDegreeModel

/-! # Preserving full masks, low body digits and every incident body sum -/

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


def degreeView (X : System k) :=
  (fun j ↦ (X j).1, fun j ↦ lower k (X j).2, degrees k (fun j ↦ (X j).2))

def labelledRows (A : Coefficients k) (s : Secret k) (e : NoiseT) (x : Edge k → Z) :
    System k := fun j ↦ (A j, dotProduct (binaryEmbed s) (A j) + embedDigit k (x j) + e j)

theorem degrees_embed (x : Edge k → Z) (i : Fin N) :
    degrees k (fun j ↦ embedDigit k (x j)) i = embedDigit k (degrees k x i) := by
  rw [degree_apply,degree_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold edgeAt
  split_ifs <;> simp

theorem degree_view_eq (A : Coefficients k) (s : Secret k) (e : NoiseT)
    (x : Edge k → Z) (hx : degrees k x = degrees k (productBit k s)) :
    degreeView k (labelledRows k A s e x) = degreeView k (equations k A s e) := by
  unfold degreeView
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    simp only [labelledRows,equations,map_add,lower_embed]
  let b := fun j ↦ dotProduct (binaryEmbed s) (A j)
  change degrees k (b + (fun j ↦ embedDigit k (x j)) + e) =
    degrees k (b + (fun j ↦ embedDigit k (productBit k s j)) + e)
  have he : degrees k (fun j ↦ embedDigit k (x j)) =
      degrees k (fun j ↦ embedDigit k (productBit k s j)) := by
    funext i
    rw [degrees_embed,hx,degrees_embed]
  rw [map_add,map_add,he,map_add,map_add]

def labelShift (v : LabelModel k) : Coefficients k :=
  fun j i ↦ embedDigit k (v.coeff i j)

def labelOffset (v : LabelModel k) : System k :=
  fun j ↦ (incident k j - labelShift k v j, embedDigit k (v.bias j))

theorem label_dot (v : LabelModel k) (s : Secret k) (j : Edge k) :
    dotProduct (binaryEmbed s) (labelShift k v j) =
      embedDigit k (linearLabels k v.coeff s j) := by
  rw [linearLabels,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [binaryEmbed,h,labelShift]

theorem label_simulate (C : Coefficients k) (s : Secret k) (e : NoiseT) (v : LabelModel k) :
    addRows k (labelOffset k v) (plainCut k C s e) =
      labelledRows k (C - labelShift k v) s e (v.eval k s) := by
  funext j
  simp only [addRows,labelOffset,plainCut,cutSystem,Bool.false_eq_true,ite_false,sub_zero,
    labelledRows,Pi.sub_apply,dotProduct_sub,label_dot,LabelModel.eval,Pi.add_apply,map_add]
  apply Prod.ext <;> dsimp <;> abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
