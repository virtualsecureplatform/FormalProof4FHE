import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniPublic

/-! # Uniformity after filling inactive coordinates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini

variable {l m : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


def combineMasks (h : LayoutFit k l m) : ((Tbl) × Matrix (Fin n) (Fin m) R) →+ (Tbl) where
  toFun x := masks k h x.1 x.2
  map_zero' := by
    funext j i
    simp [masks]
  map_add' x y := by
    funext j i
    simp only [masks,Prod.fst_add,Prod.snd_add,Pi.add_apply,Matrix.add_apply,map_add]
    split <;> rfl

theorem combine_onto (h : LayoutFit k l m) : Function.Surjective (combineMasks k h) := by
  intro A
  let F := fun j i ↦ ((A j (Fin.castLE h.cols i)).val : R)
  let G := Function.extend (Fin.castLEEmb h.rows) F 0
  refine ⟨(A,Matrix.of fun i j ↦ G j i),?_⟩
  funext j i
  change (if p : i.val < n then cut k h (G (Fin.castLEEmb h.rows j) ⟨i.val,p⟩) else A j i) = A j i
  unfold G
  rw [(Fin.castLEEmb h.rows).injective.extend_apply]
  split
  · simp only [F,map_natCast,ZMod.natCast_zmod_val]
    rfl
  rfl

theorem combine_uniform (ht : LayoutFit k l m) (F : (Tbl) → ℝ) :
    (𝔼 C, 𝔼 A, F (masks k ht C A)) = 𝔼 A, F A := by
  let r := combineMasks k ht
  have he : (𝔼 x : (Tbl) × Matrix (Fin n) (Fin m) R, F (r x)) = 𝔼 C, 𝔼 A, F (masks k ht C A) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    rfl
  rw [← he]
  have h (A : Tbl) : (𝔼 C, F (r C)) = 𝔼 C, F (r C + A) := by
    obtain ⟨E,rfl⟩ := combine_onto k ht A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add r C E).symm
  calc
    _ = 𝔼 A : Tbl, 𝔼 C, F (r C + A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : (Tbl) × Matrix (Fin n) (Fin m) R) : (𝔼 A, F (r C + A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (r C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
