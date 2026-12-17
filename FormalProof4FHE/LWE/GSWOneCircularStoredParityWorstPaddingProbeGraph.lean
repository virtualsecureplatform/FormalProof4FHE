import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbePrediction

/-! # The accepting completions form the graph of an affine map -/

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

abbrev HighMasks := Edge k → Fin N → ZMod (radixSize k)

def completeHigh (X : System k) (U : HighMasks k) (v : Labels k) : System k :=
  fun j ↦ ((X j).1 + embedDigit k ∘ U j,(X j).2 + embedDigit k (v j))

def graphValue (s : Secret k) (U : HighMasks k) : Labels k :=
  fun j ↦ productBit k s j + dotProduct (binaryEmbed s) (U j)

theorem complete_projection (p : Picks k) (C : Coefficients k) (U : HighMasks k) :
    restrictMasks k p (C + fun j ↦ embedDigit k ∘ U j) = restrictMasks k p C := by
  funext t l
  change lower k (C (p t) l + embedDigit k _) = lower k (C (p t) l)
  rw [map_add,lower_embed,add_zero]

theorem complete_form (C : Coefficients k) (s : Secret k) (e : NoiseT)
    (U : HighMasks k) (v : Labels k) :
    completeHigh k (labelled k C s e 0) U v =
      labelled k (C + fun j ↦ embedDigit k ∘ U j) s e
        (fun j ↦ v j - dotProduct (binaryEmbed s) (U j)) := by
  funext j
  refine Prod.ext rfl ?_
  have hd : dotProduct (binaryEmbed s) (embedDigit k ∘ U j) =
      embedDigit k (dotProduct (binaryEmbed s) (U j)) := by
    simp only [dotProduct,map_sum,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [binaryEmbed]
    split <;> simp
  simp only [completeHigh,labelled,Pi.zero_apply,map_zero,Pi.add_apply,dotProduct_add,hd,map_sub]
  abel

theorem graph_test (F : System k → Bool) (p : Picks k) (C : Coefficients k)
    (b : ℕ) (h : recognizes k F p b (restrictMasks k p C))
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b)
    (U : HighMasks k) (v : Labels k) :
    F (completeHigh k (labelled k C s e 0) U v) = true ↔ v = graphValue k s U := by
  rw [complete_form,h _ (complete_projection k p C U) s e he]
  simp only [funext_iff,graphValue,sub_eq_iff_eq_add]

theorem graph_extract (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k)
    (C : Coefficients k) (b : ℕ) (h : recognizes k F p b (restrictMasks k p C))
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b)
    (U : HighMasks k) (v : Labels k) (ha : F (completeHigh k (labelled k C s e 0) U v) = true)
    (j : Edge k) :
    readBits k F j (completeHigh k (labelled k C s e 0) U v) = s := by
  have hc : recognizes k F p b (restrictMasks k p (C + fun t ↦ embedDigit k ∘ U t)) := by
    rw [complete_projection]
    exact h
  rw [complete_form] at ha ⊢
  rw [(hc _ rfl s e he _).mp ha]
  exact read_correct k hk F p _ b hc s e he j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
