import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeDifference

/-! # Small integer multipliers for arbitrary dyadic step lengths -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


def carry (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (2*carry d t) % d t

def times (d : ℕ → ℕ) (t : ℕ) := (2*carry d t) / d t

def leftOver (d : ℕ → ℕ) (t : ℕ) := 2^(w-t) * carry d t

def build (d : ℕ → ℕ) (Y : ℕ → Equation k) : ℕ → Equation k
  | 0 => 0
  | t+1 => build d Y t + times d t • Y t

theorem split_weight (d : ℕ → ℕ) (t : ℕ) (ht : t < w) :
    leftOver k d t = leftOver k d (t+1) + times d t * (stepWeight k t * d t) := by
  have he : w-t = w-(t+1)+1 := by omega
  unfold leftOver stepWeight times
  rw [he,pow_succ,carry]
  have h := congrArg (fun x ↦ 2^(w-(t+1)) * x) (Nat.mod_add_div (2*carry d t) (d t))
  linarith only [h]

theorem bounded (d : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) (hd : ∀ t < w, 1 ≤ d t ∧ d t ≤ m)
    (t : ℕ) (ht : t ≤ w) : carry d t ≤ m ∧ times d t ≤ 2*m := by
  have hh : carry d t ≤ m := by
    cases t with
    | zero => exact hm
    | succ t =>
      have he := hd t ht
      exact (Nat.mod_lt _ he.1).le.trans he.2
  exact ⟨hh,(Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hh)⟩

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
