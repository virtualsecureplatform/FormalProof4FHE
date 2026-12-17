import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateGap

/-! # Sharing the carry state across all tests at the next level -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Gates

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


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


variable {m q b : ℕ}
local notation "L" => (m*q*(m*m))
local notation "Test" f:arg Y:arg => accepts k f Y


def stateCost {β : Type} [CommSemiring β] (u d v a : β) :=
  u*((d+1)*transition d v a)

theorem state_gate (hm : 1 ≤ m) (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (ht : t ≤ w) : Builds raw (state k X f t) (stateCost t m L b) := by
  unfold stateCost
  induction t with
  | zero =>
    rw [zero_mul]
    have hc (i : Fin (m+1)) : Builds raw
        {lamp (fun Y ↦ carry (gaps k X f Y) 0 = i.val)} 0 := Can.const (1 = i.val)
    simpa only [state,mul_zero,zero_add] using
      (Builds.wires (Set.Subset.rfl : raw ⊆ raw)).parallel (bank _ hc)
  | succ t ih =>
    rw [Nat.succ_mul]
    apply (ih (by omega)).series
    have hc (i : Fin (m+1)) : Builds (state k X f t)
        {lamp (fun Y ↦ carry (gaps k X f Y) (t+1) = i.val)} (transition m L b) :=
      lookup k hm X hf t (by omega) (fun x y ↦ (2*x)%y = i.val)
    have hw : Builds (state k X f t) raw 0 := .wires Set.subset_union_left
    simpa only [state,Fintype.card_fin,zero_add] using hw.parallel (bank _ hc)

theorem times_gate (hm : 1 ≤ m) (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (ht : t ≤ w) (P : ℕ → Prop) :
    Can raw (fun Y ↦ P (times (gaps k X f Y) t)) (stateCost w m L b+transition m L b) :=
  ((state_gate k hm X hf t ht).series
    (lookup k hm X hf t ht (fun x y ↦ P ((2*x)/y)))).budget
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _)

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
