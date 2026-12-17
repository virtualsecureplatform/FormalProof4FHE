import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyInput

/-! # Testing the centered residual with a fixed secret -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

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


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

def phaseCost {α : Type} [CommSemiring α] (m u a : α) :=
  Cell.diffCost u (u*a) (m*(u*a+Gates.addPrice u))

def residue (h : Room) (s : Secret l) (f : Trial k l) (Y : Batch l) :=
  (f.answer Y).2 - dotProduct (binaryEmbed s) (part k h (f.answer Y))

theorem phase_gate (h : Room) (s : Secret l) {f : Trial k l} {a : ℕ}
    (hf : Cheap k f a) :
    Has raw ww (residue k h s f) (phaseCost n ww a) := by
  have hu : Has raw ww (fun Y ↦ (f.answer Y).2) (ww*a) := by
    simpa only [Fintype.card_fin] using! bank _ (hf.2 Prod.snd (Or.inl rfl))
  have hv (i : Fin n) : Has raw ww (fun Y ↦ part k h (f.answer Y) i) (ww*a) := by
    simpa only [Fintype.card_fin] using! bank _
      (hf.2 (fun y ↦ y.1 (Fin.castLE h.cols i)) (Or.inr ⟨_,rfl⟩))
  have ht := dot_gate (Gates.mod_size k) s (fun Y ↦ part k h (f.answer Y)) hv
  unfold residue
  simpa only [sub_eq_add_neg] using! plus (Gates.mod_size k) hu (negate (Gates.mod_size k) ht)

theorem high_gate {f : Batch l → T} {a : ℕ} (hf : Has raw ww f a) (t : ℕ) :
    Builds raw {fun Y ↦ decide (¬ (mag (f Y)).natAbs ≤ t)} ((a+ww)+(a+ww)+1) := by
  have he (x : T) : decide (¬ (mag x).natAbs ≤ t) =
      (decide (t+1 ≤ x.val) && !decide (D*D-t ≤ x.val)) := by
    rw [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  simp only [he]
  exact combine (IntervalCover.Circuit.Gates.Validation.threshold (Gates.mod_size k) hf (t+1))
    (IntervalCover.Circuit.Gates.Validation.threshold (Gates.mod_size k) hf (D*D-t))
    (fun b c ↦ b && !c)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
