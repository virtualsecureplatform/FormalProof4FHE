import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSecurity
import FormalProof4FHE.LWE.GSWOneCircularStoredParityHashGates

/-! # Compressing selected columns of the GSW batch -/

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

def mix (A B : AType) : AType :=
  Matrix.of fun i j ↦ if I j then A i j else B i j

def joinBody (a b : Body k) : Body k :=
  fun j ↦ if I j then a j else b j

theorem vec_mix (u : Fin N → R) (A B : AType) :
    u ᵥ* mix k I A B = joinBody k I (u ᵥ* A) (u ᵥ* B) := by
  funext j
  cases h : I j <;> simp [mix,joinBody,vecMul,dotProduct,h]

variable (F : Secret k → Guess k)

def indexedDriver (X : HType × AType) := do
  let B ← $ᵗ AType
  let s ← $ᵗ Secret k
  let A := mix k I X.2 B
  Correction.Affine.Lossy.check k (F s) s A (binaryEmbed s ᵥ* A)

def indexedGame := do
  let H ← $ᵗ HType
  let C ← $ᵗ CType
  let E ← Z
  let B ← $ᵗ AType
  let s ← $ᵗ Secret k
  Correction.Affine.Lossy.check k (F s) s (mix k I (C * H + E) B)
    (joinBody k I ((binaryEmbed s ᵥ* C) ᵥ* H) (binaryEmbed s ᵥ* B))

abbrev driver := indexedDriver k I (fun _ ↦ f)
abbrev game := indexedGame k I (fun _ ↦ f)

theorem mix_uniform (g : AType → ProbComp Bool) :
    evalDist (do
      let A ← $ᵗ AType
      let B ← $ᵗ AType
      g (mix k I A B)) = evalDist (($ᵗ AType) >>= g) := by
  let F := fun A B : AType ↦ g (A + mix k I 0 B)
  have he (A : AType) :
      evalDist (($ᵗ AType) >>= fun B ↦ g (mix k I A B)) =
      evalDist (($ᵗ AType) >>= F A) := by
    rw [← evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective A)
      (fun B ↦ g (mix k I A B))]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    have hh : mix k I A (A+B) = A + mix k I 0 B := by
      ext i j
      cases h : I j <;> simp [mix,h]
    rw [hh]
  refine Eq.trans (evalDist_bind_congr' ($ᵗ AType) he) ?_
  rw [evalDist_bind_bind_swap]
  refine Eq.trans ?_ (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ AType) (by simp) (($ᵗ AType) >>= g))
  exact evalDist_bind_congr' _ fun B ↦ evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective (mix k I 0 B)) g

theorem random :
    evalDist (LearningWithErrors.randomExperiment MP (driver k I f)) =
    evalDist (LearningWithErrors.randomExperiment MP (Correction.Affine.Lossy.driver k f)) := by
  simp only [LearningWithErrors.randomExperiment,matrixMaskProblem,LearningWithErrors.uniformDistr,
    driver,indexedDriver,Correction.Affine.Lossy.driver,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  exact mix_uniform k I (fun A ↦ do
    let s ← $ᵗ Secret k
    Correction.Affine.Lossy.check k f s A (binaryEmbed s ᵥ* A))

theorem indexed_remove :
    tvDist (LearningWithErrors.realExperiment MP (indexedDriver k I F)) (indexedGame k I F) ≤ noise k := by
  simp only [LearningWithErrors.realExperiment,matrixMaskProblem,LearningWithErrors.distr,
    indexedDriver,indexedGame,bind_assoc,pure_bind,vec_mix,vecMul_add,vecMul_vecMul]
  apply tvDist_bind_left_le_const'
  intro H
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const
  intro E he
  apply tvDist_bind_left_le_const'
  intro B
  apply tvDist_bind_left_le_const'
  intro s
  let u := binaryEmbed s ᵥ* (C * H)
  let v := binaryEmbed s ᵥ* B
  let w := binaryEmbed s ᵥ* E
  have hi : joinBody k I (u+w) v = joinBody k I u v + joinBody k I w 0 := by
    funext j
    cases h : I j <;> simp [joinBody,h]
  rw [hi]
  refine flood (wideRadius k) (retries k) _ _ _ ?_
    (fun y ↦ pure (decide (F s (save (mix k I (C * H + E) B,
      y + signal (native k) (publicSamples k) s)) = s)))
  intro j
  cases h : I j
  · simp only [joinBody,h,Bool.false_eq_true,ite_false,Pi.zero_apply]
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (N * narrowPrecision k))
  simpa [joinBody,h,w] using small k s E he j


theorem remove :
    tvDist (LearningWithErrors.realExperiment MP (driver k I f)) (game k I f) ≤ noise k :=
  indexed_remove k I (fun _ ↦ f)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
