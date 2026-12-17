import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowMean

/-! # Retaining the exact product whenever the observation changes -/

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


abbrev Coins := Edge k → Bool

def coinModel (b : Coins k) : LabelModel k :=
  ⟨0,fun i j ↦ if i = j.val.1 then (if b j then 1 else 0) else 0⟩

theorem coin_eval (b : Coins k) (s : Secret k) (j : Edge k) :
    (coinModel k b).eval k s j = guessLabel k s j (b j) := by
  simp only [coinModel,LabelModel.eval,zero_add,linearLabels,Finset.sum_apply]
  rw [Finset.sum_eq_single j.val.1]
  · cases h : s j.val.1 <;> cases hb : b j <;> simp [guessLabel,h,hb]
  · intro i _ hi'
    split <;> simp [hi']
  simp

def visibleEdge (R : Observation k) (s : Secret k) (y : NoiseT) (j : Edge k) :=
  s j.val.1 = true ∧ ¬R j (y j) (y j + embedDigit k 1)

noncomputable def retainVisible (R : Observation k) (s : Secret k) (y : NoiseT)
    (b : Coins k) : Coins k :=
  fun j ↦ if visibleEdge k R s y j then s j.val.2 else b j

noncomputable def randomizedRows (R : Observation k) (A : Coefficients k) (s : Secret k)
    (e : NoiseT) (b : Coins k) :=
  labelledRows k A s e ((coinModel k (retainVisible k R s (unlabelledBody k s e A) b)).eval k s)

def sameObservation (R : Observation k) (X Y : System k) :=
  (∀ j, (X j).1 = (Y j).1) ∧ ∀ j, R j (X j).2 (Y j).2

theorem retain_match (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (y : NoiseT) (b : Coins k) (j : Edge k) :
    rowMatch k R s j (y j) (retainVisible k R s y b j) := by
  have h : R j (y j + embedDigit k 1) (y j) ↔ R j (y j) (y j + embedDigit k 1) :=
    ⟨hr.2 j _ _,hr.2 j _ _⟩
  by_cases hv : R j (y j) (y j + embedDigit k 1) <;>
    cases ha : s j.val.1 <;> cases hc : s j.val.2 <;> cases hb : b j <;>
    simp [rowMatch,retainVisible,visibleEdge,guessLabel,productBit,binaryEmbed,ha,hc,hb,hr.1,h,hv]

theorem randomized_same (R : Observation k) (hr : regularObservation k R)
    (A : Coefficients k) (s : Secret k) (e : NoiseT) (b : Coins k) :
    sameObservation k R (equations k A s e) (randomizedRows k R A s e b) := by
  refine ⟨fun _ ↦ rfl,?_⟩
  intro j
  simp only [equations,randomizedRows,labelledRows,coin_eval]
  rw [add_right_comm _ _ (e j),add_right_comm _ _ (e j)]
  exact retain_match k R hr s (unlabelledBody k s e A) b j

theorem visible_price (R : Observation k) (s : Secret k) (y : NoiseT) (j : Edge k) :
    rowPrice k R s j (y j) = if visibleEdge k R s y j then 2 else 1 := by
  unfold rowPrice visibility visibleEdge
  split_ifs <;> grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
