import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureChange

/-! # Simulating arbitrary deleted cliques from a hidden subset -/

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


def maskOff (S : Finset (Fin N)) (s : Secret k) : Secret k :=
  fun a ↦ if a ∈ S then false else s a

theorem subset_model (S : Finset (Fin N)) (A : Coefficients k) (s : Secret k) (e : NoiseT) :
    labelledRows k A s e ((knownModel k (maskOff k S s)).eval k s) =
      omitInternal k S A s e := by
  unfold omitInternal
  apply congrArg (labelledRows k A s e)
  funext j
  rw [known_eval]
  by_cases ha : j.val.1 ∈ S <;> by_cases hb : j.val.2 ∈ S <;>
    simp [productBit,binaryEmbed,maskOff,ha,hb] <;>
    cases h₁ : s j.val.1 <;> cases h₂ : s j.val.2 <;> simp

theorem layout_subset (U : Finset (Fin N)) (hc : U.card = d) :
    ∃ σ : Order d k, inside k σ = U := by
  let L : Fin d ≃ ↥U := Fintype.equivOfCardEq (by simp [hc])
  let R : Fin (N-d) ≃ {i : Fin N // i ∉ U} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl]; simp [hc])
  let σ := (Equiv.sumCongr L R).trans (Equiv.sumCompl (· ∈ U))
  refine ⟨σ,?_⟩
  ext i
  rw [inside,Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (L j).property
  intro hi'
  refine ⟨L.symm ⟨i,hi'⟩,Finset.mem_univ _,?_⟩
  change (L (L.symm ⟨i,hi'⟩)).val = i
  rw [Equiv.apply_symm_apply]

def zeroFill (σ : Order d k) (b : extBits) : Secret k :=
  Restriction.join σ Bool ((fun _ ↦ false),b)

theorem zero_disclose (σ : Order d k) (s : Secret k) :
    zeroFill k σ (disclose k σ s) = maskOff k (inside k σ) s := by
  funext a
  obtain ⟨x,rfl⟩ := σ.surjective a
  cases x <;> simp [zeroFill,Restriction.join,maskOff,inside,disclose]

theorem mask_twice (U S : Finset (Fin N)) (hs : U ⊆ S) (s : Secret k) :
    maskOff k S (maskOff k U s) = maskOff k S s := by
  funext a
  by_cases ha : a ∈ U
  · simp [maskOff,hs ha]
  simp [maskOff,ha]

theorem disclose_uniform (σ : Order d k) (G : extBits → ℝ) :
    (𝔼 s : Secret k, G (disclose k σ s)) = 𝔼 b, G b := by
  have h : (𝔼 s : Secret k, G (disclose k σ s)) =
      𝔼 t : Prediction.Bits d × extBits, G t.2 :=
    Fintype.expect_equiv (Restriction.join σ Bool).symm _ _ (fun _ ↦ rfl)
  rw [h,← Finset.univ_product_univ,Finset.expect_product]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
