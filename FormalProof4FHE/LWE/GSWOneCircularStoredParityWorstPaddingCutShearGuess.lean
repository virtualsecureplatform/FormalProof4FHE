import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearCover

/-! # One small integer guess absorbs the outer product -/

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



def weightSum (s : Secret k) (w : Fin N → ℕ) := ∑ i, if s i then w i else 0

theorem weight_sum_le (s : Secret k) (w : Fin N → ℕ) (h : ∀ i, w i ≤ m) :
    weightSum k s w ≤ N*m := by
  refine le_trans (b := ∑ _i : Fin N, m) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  split
  · exact h i
  exact Nat.zero_le _

def shearGuess (s : Secret k) (w : Slopes k m) : Fin (N*m+1) :=
  ⟨weightSum k s (fun i ↦ (w i).val),
    Nat.lt_succ_of_le (weight_sum_le k s _ (fun i ↦ Nat.le_of_lt_succ (w i).isLt))⟩

def shearOffset (d : ℕ) (z : ShearSeed k m) (a : Fin (N*m+1)) : System k :=
  fun j ↦ (shearLow k d z.1 j + shearMask k z.2.1 z.2.2 j, (a.val:T) * z.2.2 j)

def shearError (d : ℕ) (Y : Coefficients k) (s : Secret k) (e : NoiseT) : NoiseT :=
  fun j ↦ e j - dotProduct (binaryEmbed s) (shearLow k d Y j)

theorem shear_error_le (d : ℕ) (Y : Coefficients k) (s : Secret k) (e : NoiseT)
    (b : ℕ) (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b) (j : Edge k) :
    (LatticeCrypto.centeredRepr (shearError k d Y s e j)).natAbs ≤ b + N*2^d := by
  let w := fun i ↦ (Y j i).val % 2^d
  have hx : dotProduct (binaryEmbed s) (shearLow k d Y j) = (↑(weightSum k s w) : T) := by
    simp only [dotProduct,weightSum,Nat.cast_sum,shearLow,binaryEmbed]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [w]
  unfold shearError
  rw [hx]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (he j)
    ((centeredRepr_natCast_natAbs_le _).trans
      (weight_sum_le k s w (fun _ ↦ (Nat.mod_lt _ (by positivity)).le))))

theorem shear_equation (d : ℕ) (z : ShearSeed k m) (A : Coefficients k) (s : Secret k)
    (e : NoiseT) :
    addRows k (shearOffset k d z (shearGuess k s z.2.1)) (equations k A s e) =
      equations k (shearStep k d z A) s (shearError k d z.1 s e) := by
  funext j
  have hx : dotProduct (binaryEmbed s) (shearMask k z.2.1 z.2.2 j) =
      ((shearGuess k s z.2.1).val:T) * z.2.2 j := by
    simp only [dotProduct,shearMask,binaryEmbed,shearGuess,weightSum,Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  apply Prod.ext
  · simp only [addRows,equations,shearOffset,shearStep,Pi.add_apply,add_assoc]
  simp only [addRows,equations,shearOffset,shearStep,Pi.add_apply,dotProduct_add,hx,shearError]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
