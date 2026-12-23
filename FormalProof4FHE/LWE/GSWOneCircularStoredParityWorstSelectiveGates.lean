import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelective

/-! # Binary LWE test for the selective replacement -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

local instance dim_ne (j : ℕ) : NeZero (dimension j) :=
  ⟨by have := dimension_ge j; omega⟩

def rowTest := shift (randomRowHybridReduction N D M (narrow k) (driver k I f))

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary D M (narrow k)) (rowTest k I f)

noncomputable def rate := Pr[= true | game k I f].toReal

theorem finite (F : ∀ j, Guess j) :
    |wins k (F k) - rate k I (F k)| ≤ N * cost k I (F k) + noise k := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (remove k I (F k))
  have hm : LearningWithErrors.realAdvantage MP (driver k I (F k)) = N * cost k I (F k) := by
    rw [matrixMask_advantage_eq_card_mul_randomRowLWE,binary_cost]
    rfl
  rw [← hm,advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl (random k I (F k)),Correction.Affine.Lossy.random k F,
    abs_sub_comm _ (wins k (F k))]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl h)


abbrev Randomness (j : ℕ) := (Fin (size j) → ZMod (modulus j)) × Fin (dimension j) ×
  (Fin (dimension j) → (Fin (size j) → ZMod (modulus j)) × Body j) × Table j × Secret j × Body j

def sampleCoins : ProbComp (Randomness k) := do
  let b ← $ᵗ (Fin D → R)
  let i ← $ᵗ Fin N
  let r ← Fin.mOfFn N (coins (d := D) (m := M) (narrow k) i)
  let B ← $ᵗ AType
  let s ← $ᵗ Secret k
  let e ← ProbComp.sampleIID M (fresh k)
  return (b,i,r,B,s,e)

variable (F : Secret k → Guess k)

def indexedTest := shift (randomRowHybridReduction N D M (narrow k) (indexedDriver k I F))

def indexedEvaluate (t : Randomness k) (x : ShortBatch k) :=
  let A := mix k I (rows t.2.1 t.1 t.2.2.1 x) t.2.2.2.1
  let s := t.2.2.2.2.1
  outcome k (F s) s t.2.2.2.2.2 A (binaryEmbed s ᵥ* A)

theorem indexed_law :
    indexedTest k I F = fun x ↦ sampleCoins k >>= fun t ↦ pure (indexedEvaluate k I F t x) := by
  funext x
  simp only [indexedTest,shift,randomRowHybridReduction,rowHybridReduction,Correction.Affine.Lossy.Gates.draw,
    map_eq_bind_pure_comp,Function.comp_def,indexedDriver,Correction.Affine.Lossy.check,
    sampleCoins,indexedEvaluate,outcome,bind_assoc,pure_bind]

theorem indexed_mixture {a : ℕ} (hf : ∀ s, Fits k (F s) a) :
    Mixture (batch (modulus k) D M (width k)) (indexedTest k I F) (gates N D M (width k) a) := by
  rw [indexed_law]
  apply of_coins
  rintro ⟨b,i,r,B,s,e⟩
  have hq : modulus k = 2^(width k) := by unfold modulus; rfl
  let A := fun x ↦ mix k I (rows i b r x) B
  have ha : ∀ l j, Has (batch (modulus k) D M (width k)) (width k)
      (fun x ↦ A x l j) (rowCost D (width k)) := by
    intro l j
    cases h : I j
    · simp only [A,mix,Matrix.of_apply,h,Bool.false_eq_true,ite_false]
      exact (constant _).budget (Nat.zero_le _)
    simp only [A,mix,Matrix.of_apply,h,ite_true]
    exact rows_size hq i b r l j
  exact build k (F s) (hf s) s e A (fun x ↦ binaryEmbed s ᵥ* A x)
    ha (linear hq _ ha _) (Nat.le_add_left _ _)


abbrev evaluate := indexedEvaluate k I (fun _ ↦ f)

theorem law :
    rowTest k I f = fun x ↦ sampleCoins k >>= fun t ↦ pure (evaluate k I f t x) :=
  indexed_law k I _

theorem mixture {a : ℕ} (hf : Fits k f a) :
    Mixture (batch (modulus k) D M (width k)) (rowTest k I f) (gates N D M (width k) a) :=
  indexed_mixture k I (fun _ ↦ f) (fun _ ↦ hf)

theorem transfer (hl : Hard size) (B : Polynomial ℕ) (J : ∀ j, Fin (count j) → Bool)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (|wins j (F j) - rate j (J j) (F j)|)) := by
  have hh := discharge hl B (fun j ↦ rowTest j (J j) (F j))
    (fun j ↦ mixture j _ _ (hf j))
  have hu := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    Affine.Lossy.poly hh
  refine negligible_of_le ?_ (negligible_ofReal_add hu Affine.Lossy.negligible_noise)
  intro j
  rw [Affine.Lossy.poly_eval]
  exact ENNReal.ofReal_le_ofReal (finite j (J j) F)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
