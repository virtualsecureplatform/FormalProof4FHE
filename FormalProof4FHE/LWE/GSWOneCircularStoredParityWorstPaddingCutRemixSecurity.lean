import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixSearch

/-! # Linearly many required products in the original dimension -/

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
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀


theorem active_count :
    Fintype.card {j : Edge k // live k (atRoot k) j} ≤ dimension (atRoot k)^2 := by
  let f : {j : Edge k // live k (atRoot k) j} →
      Fin (dimension (atRoot k)) × Fin (dimension (atRoot k)) := fun j ↦
    (⟨j.val.val.1.val,lt_trans j.val.property j.property⟩,⟨j.val.val.2.val,j.property⟩)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Subtype.ext (Prod.ext
      (Fin.ext (congrArg (fun z ↦ z.1.val) he)) (Fin.ext (congrArg (fun z ↦ z.2.val) he))))
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Fintype.card_le_of_injective f hi

theorem linear_count :
    Fintype.card {j : Edge k // live k (atRoot k) j} ≤ (2*25^5) * N := by
  refine (active_count k).trans ?_
  have hs : (atRoot k+1)^2 ≤ 25*(k+1) := by
    have := Nat.le_sqrt.mp (le_refl (Nat.sqrt k))
    unfold atRoot
    nlinarith
  rw [dim_formula,dim_formula]
  calc
    _ = 4*((atRoot k+1)^2)^5 := by ring
    _ ≤ 4*(25*(k+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = _ := by ring

theorem circular_of_linear_table (hl : Hard dimension) (K L : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i), ∃ F : Batch (atRoot i) → System i,
      computes i F (K.eval i) ∧ 1 ≤ ((L.eval i : ℕ):ℝ) * success i h F (tolerance i)) :
    Circular := by
  apply circular_of_table hl
  intro P
  refine ⟨K,L,?_⟩
  filter_upwards [ht,tolerance_le P] with i hi hr
  intro h
  obtain ⟨F,hf,hu⟩ := hi h
  exact ⟨F,hf,hu.trans (mul_le_mul_of_nonneg_left
    (success_mono i h F hr) (Nat.cast_nonneg _))⟩

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
