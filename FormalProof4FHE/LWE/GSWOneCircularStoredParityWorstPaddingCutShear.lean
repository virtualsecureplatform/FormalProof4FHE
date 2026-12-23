import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMove

/-! # Rank one translations at a power of two modulus -/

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



abbrev Slopes (m : ℕ) := Fin N → Fin (m+1)

def shearMask (w : Slopes k m) (u : NoiseT) : Coefficients k :=
  fun j i ↦ (w i).val * u j

noncomputable def shearMean (f : Coefficients k → ℝ) (w : Slopes k m)
    (A : Coefficients k) := 𝔼 u, f (A + shearMask k w u)

theorem shear_period (f : Coefficients k → ℝ) (w : Slopes k m)
    (A : Coefficients k) (u : NoiseT) :
    shearMean k f w (A + shearMask k w u) = shearMean k f w A := by
  apply Fintype.expect_equiv (Equiv.addLeft u)
  intro v
  have he : shearMask k w (Equiv.addLeft u v) = shearMask k w u + shearMask k w v := by
    change shearMask k w (u+v) = _
    funext j i
    simp only [shearMask,Pi.add_apply,mul_add]
  rw [he,add_assoc]

def moveColumn (i : Fin N) (x : NoiseT) : Coefficients k :=
  fun j ↦ Pi.single i (x j)

theorem shear_parallel (hk : 1 ≤ k) (hd : m < 2^d) (f : Coefficients k → ℝ)
    (w : Slopes k m) (i : Fin N) (x : NoiseT) :
    parallelMoves (fun a ↦ shearMean k f (Function.update w i a))
      (moveColumn k i (fun j ↦ (2:T)^d * x j)) := by
  intro a b hab
  have hq : radixSize k * radixSize k = 2^(2*scale k + 2*scale k) := by
    rw [Disclosure.Selective.Counts.radix_size k hk,pow_add]
  obtain ⟨z,hz⟩ := Overlap.wrong d hq hd a b hab
  let v : NoiseT := fun j ↦ z * x j
  refine ⟨shearMask k (Function.update w i a) v,fun A ↦ shear_period k f _ A v,?_⟩
  intro A
  have he : shearMask k (Function.update w i a) v =
      moveColumn k i (fun j ↦ (2:T)^d * x j) + shearMask k (Function.update w i b) v := by
    funext j l
    by_cases h : l = i
    · subst l
      simp only [shearMask,Function.update_self,moveColumn,Pi.add_apply,Pi.single_eq_same,v,hz]
      ring
    simp [shearMask,moveColumn,h]
  rw [he,← add_assoc]
  exact shear_period k f _ _ v

theorem slope_resample {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (g : (α → β) → ℝ) (i : α) :
    (𝔼 w, 𝔼 a, g (Function.update w i a)) = 𝔼 w, g w := by
  let swap := fun p : (α → β) × β ↦ (Function.update p.1 i p.2,p.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨w,a⟩
    simp [swap]
  have he := Fintype.expect_equiv hs.toPerm (fun p ↦ g (Function.update p.1 i p.2))
    (fun p ↦ g p.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
