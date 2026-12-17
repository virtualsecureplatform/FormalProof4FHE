import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniBounds

/-! # A fixed smaller-table criterion for fresh one-circular security -/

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

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


theorem circular_of_smaller (hl : Hard dimension) (K L : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : Fit i (indexAt i), ∃ F : Batch (indexAt i) → System i,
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

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
