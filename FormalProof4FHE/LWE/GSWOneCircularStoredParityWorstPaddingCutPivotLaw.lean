import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivot

/-! # The target distribution with an adaptively complemented secret coordinate -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

def plainCut (C : Coefficients k) (s : Secret k) (e : NoiseT) :=
  cutSystem k C s e (fun _ ↦ false)

def starLabels (p : Pivot k) (L : Schedule k) (C : Coefficients k)
    (s : Secret k) (e : NoiseT) (j : Edge k) :=
  xor (s (p j)) (L (plainCut k C s e) j)

def starMasks (p : Pivot k) (L : Schedule k) (s : Secret k) (e : NoiseT)
    (C : Coefficients k) : Coefficients k :=
  fun j ↦ C j + stepTable k p (L (plainCut k C s e)) j

theorem star_residues (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k)
    (s : Secret k) (e : NoiseT) (C : Coefficients k) :
    sameResidues k (plainCut k (starMasks k p L s e C) s e) (plainCut k C s e) := by
  constructor
  · intro j i
    simp only [plainCut,cutSystem,starMasks,stepTable,Pi.sub_apply,Pi.add_apply,
      map_sub,map_add,step_low k hk,add_zero]
  intro j
  simp only [plainCut,cutSystem,starMasks,stepTable,dotProduct_add,map_add,map_sub]
  have h (a : Fin N) (v : Bool) :
      folded k (dotProduct (binaryEmbed s) (stepMask k a v)) = 0 := by
    simp only [dotProduct,map_sum,binaryEmbed]
    apply Finset.sum_eq_zero
    intro i _
    split <;> simp [step_low k hk]
  rw [h,add_zero]

theorem star_injective (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (hl : lowSchedule k L)
    (s : Secret k) (e : NoiseT) : Function.Injective (starMasks k p L s e) := by
  intro C A h
  have hx := hl _ _ (star_residues k hk p L s e C)
  rw [h,hl _ _ (star_residues k hk p L s e A)] at hx
  funext j
  have ht := congrFun h j
  simpa only [starMasks,hx,add_left_inj] using ht

theorem star_application (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (hl : lowSchedule k L)
    (s : Secret k) (e : NoiseT) (C : Coefficients k) :
    let A := starMasks k p L s e C
    pivotRows k p L (plainCut k C s e) = cutSystem k A s e (starLabels k p L A s e) := by
  dsimp only
  unfold starLabels
  rw [hl _ _ (star_residues k hk p L s e C)]
  funext j
  refine Prod.ext ?_ ?_
  · simp only [pivotRows,starMasks,stepTable,plainCut,cutSystem]
    abel
  simp only [pivotRows,shiftRows,starMasks,stepTable,plainCut,cutSystem,dotProduct_add,
    Bool.false_eq_true,ite_false,sub_zero]
  conv_rhs => rw [add_sub_assoc]
  erw [pivot_dot k s (p j) (L (plainCut k C s e) j)]
  abel

theorem star_law (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (hl : lowSchedule k L)
    (s : Secret k) (e : NoiseT) (F : System k → ℝ) :
    (𝔼 C, F (pivotRows k p L (plainCut k C s e))) =
      𝔼 A, F (cutSystem k A s e (starLabels k p L A s e)) := by
  have ht := star_injective k hk p L hl s e
  apply Fintype.expect_equiv (Equiv.ofBijective _ ⟨ht,Finite.surjective_of_injective ht⟩)
  intro C
  exact congrArg F (star_application k hk p L hl s e C)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
