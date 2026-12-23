import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutEstimate

/-! # Extracting a hidden edge from the parity of translated circuit outputs -/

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

def labelInput (t : Secret k) (X : System k) : System k :=
  shiftRows k (fun _ ↦ cutBits k t) X

theorem label_plain (t s : Secret k) (C : Coefficients k) (e : NoiseT) :
    labelInput k t (plainCut k C s e) = cutSystem k C s e (cutBits k t) := by
  funext j
  simp only [labelInput,shiftRows,plainCut,cutSystem,Bool.false_eq_true,ite_false,sub_zero]
  exact Prod.ext rfl (by dsimp; abel)

def pinnedLabels (j : Edge k) (F : System k → Bool) (X : System k) :=
  Finset.univ.filter (fun t : Secret k ↦
    t j.val.1 = false ∧ t j.val.2 = true ∧ F (labelInput k t X) = true)

def cutParity (j : Edge k) (F : System k → Bool) (X : System k) : Bool :=
  decide ((pinnedLabels k j F X).card % 2 = 1)

theorem pinned_law (j : Edge k) (F : System k → Bool) (b : ℕ)
    (C : Coefficients k) (h : readsCut k F b C) (s : Secret k)
    (e : NoiseT) (he : ∀ l, (mag (e l)).natAbs ≤ b) :
    pinnedLabels k j F (plainCut k C s e) =
      if cutBits k s j then {if s j.val.1 then (fun i ↦ !s i) else s} else ∅ := by
  ext t
  simp only [pinnedLabels,Finset.mem_filter,Finset.mem_univ,true_and,label_plain,h s e he,
    cut_fiber,cutBits]
  by_cases ha : s j.val.1 = true <;> by_cases hb : s j.val.2 = true <;>
    (try simp only [Bool.not_eq_true] at ha hb) <;>
    simp only [ha,hb,Bool.false_eq_true,ite_true,ite_false,Bool.false_xor,Bool.true_xor,
      Bool.not_true,Bool.not_false,Finset.mem_singleton,Finset.notMem_empty]
  all_goals grind

theorem parity_plain (j : Edge k) (F : System k → Bool) (b : ℕ)
    (C : Coefficients k) (h : readsCut k F b C) (s : Secret k)
    (e : NoiseT) (he : ∀ l, (mag (e l)).natAbs ≤ b) :
    cutParity k j F (plainCut k C s e) = cutBits k s j := by
  rw [cutParity,pinned_law k j F b C h s e he]
  cases cutBits k s j <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
