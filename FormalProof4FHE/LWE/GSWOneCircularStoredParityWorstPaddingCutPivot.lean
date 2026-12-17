import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScheduleSecure

/-! # Reversible mask changes for labels depending on a secret bit -/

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

def folded : T →+ Z where
  toFun a := lower k (a+a)
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

theorem folded_half (hk : 1 ≤ k) : folded k (halfDigit k) = 0 := by
  change lower k (halfDigit k + halfDigit k) = _
  rw [twice_half k hk,lower_embed]

def sameResidues (X Y₁ : System k) :=
  (∀ j i, folded k ((X j).1 i) = folded k ((Y₁ j).1 i)) ∧
    ∀ j, folded k (X j).2 = folded k (Y₁ j).2

def lowSchedule (L : Schedule k) :=
  ∀ X Y₁, sameResidues k X Y₁ → L X = L Y₁

abbrev Pivot := Edge k → Fin N

def stepMask (a : Fin N) (v : Bool) : VectorT :=
  fun i ↦ if i = a then (if v then -halfDigit k else halfDigit k) else 0

def stepTable (p : Pivot k) (v : Edge k → Bool) : Coefficients k :=
  fun j ↦ stepMask k (p j) (v j)

def pivotRows (p : Pivot k) (L : Schedule k) (X : System k) : System k :=
  fun j ↦ ((X j).1 + stepMask k (p j) (L X j), (shiftRows k L X j).2)

theorem step_low (hk : 1 ≤ k) (a : Fin N) (v : Bool) (i : Fin N) :
    folded k (stepMask k a v i) = 0 := by
  cases v <;> by_cases h : i = a <;> simp [stepMask,h,folded_half k hk]

theorem pivot_residues (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (X : System k) :
    sameResidues k (pivotRows k p L X) X := by
  refine ⟨?_,(shift_low k hk L X).2⟩
  intro j i
  simp only [pivotRows,Pi.add_apply,map_add,step_low k hk,add_zero]

theorem pivot_injective (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (hl : lowSchedule k L) :
    Function.Injective (pivotRows k p L) := by
  intro X Y₁ h
  have hx := hl _ _ (pivot_residues k hk p L X)
  rw [h,hl _ _ (pivot_residues k hk p L Y₁)] at hx
  funext j
  have hj := congrFun h j
  simpa only [pivotRows,shiftRows,hx,Prod.mk.injEq,add_left_inj,sub_left_inj,
    ← Prod.ext_iff] using hj

theorem pivot_dot (s : Secret k) (a : Fin N) (v : Bool) :
    dotProduct (binaryEmbed s) (stepMask k a v) -
      (if xor (s a) v then halfDigit k else 0) = -(if v then halfDigit k else 0) := by
  simp only [stepMask,dotProduct,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases h : s a <;> cases v <;> simp [binaryEmbed,h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
