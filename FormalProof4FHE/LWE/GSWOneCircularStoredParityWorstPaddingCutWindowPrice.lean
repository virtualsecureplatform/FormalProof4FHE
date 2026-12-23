import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDegreeFamily

/-! # Guessing only the pair products that change a body observation -/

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


theorem independent_factors {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (f : I → A → ℝ) :
    (𝔼 x : I → A, ∏ j, f j (x j)) = ∏ j, 𝔼 a, f j a := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum f]

abbrev Observation := Edge k → T → T → Prop

def regularObservation (R : Observation k) :=
  (∀ j x, R j x x) ∧ (∀ j x y, R j x y → R j y x)

noncomputable def visibility (R : Observation k) (j : Edge k) (x : T) : ℝ :=
  if R j x (x + embedDigit k 1) then 1 else 2

def unlabelledBody (s : Secret k) (e : NoiseT) (A : Coefficients k) (j : Edge k) : T :=
  dotProduct (binaryEmbed s) (A j) + e j

def guessLabel (s : Secret k) (j : Edge k) (b : Bool) : Z :=
  if s j.val.1 && b then 1 else 0

def rowMatch (R : Observation k) (s : Secret k) (j : Edge k) (x : T) (b : Bool) :=
  R j (x + embedDigit k (productBit k s j)) (x + embedDigit k (guessLabel k s j b))

noncomputable def rowPrice (R : Observation k) (s : Secret k) (j : Edge k) (x : T) : ℝ :=
  if s j.val.1 then visibility k R j x else 1

theorem price_correct (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (j : Edge k) (x : T) :
    rowPrice k R s j x * (𝔼 b, flag (rowMatch k R s j x b)) = 1 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  have h : R j (x + embedDigit k 1) x ↔ R j x (x + embedDigit k 1) :=
    ⟨hr.2 j _ _,hr.2 j _ _⟩
  cases ha : s j.val.1 <;> cases hb : s j.val.2 <;>
    simp [rowPrice,visibility,rowMatch,productBit,guessLabel,ha,hb,binaryEmbed,flag,hr.1,h] <;>
    split <;> norm_num

noncomputable def matchPrice (R : Observation k) (s : Secret k) (y : NoiseT) :=
  ∏ j, rowPrice k R s j (y j)

theorem match_price (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (y : NoiseT) :
    matchPrice k R s y *
      (𝔼 b : Edge k → Bool, ∏ j, flag (rowMatch k R s j (y j) (b j))) = 1 := by
  rw [independent_factors (fun j b ↦ flag (rowMatch k R s j (y j) b)),matchPrice,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ ↦ price_correct k R hr s j _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
