import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateLogic

/-! # The circuit for declining a scalar trial -/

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


def validity {β : Type} [CommSemiring β] (a : β) := 0+(a+a+1)+1

def acceptCost {β : Type} [CommSemiring β] (u v a : β) :=
  u*(v*(validity a+1)+1+1)+1

theorem valid_gate (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (z : Choice m q) :
    Can raw (fun Y ↦ valid k m q (accepts k f Y) X t z) (validity b) := by
  have hh (a : T) : Can raw (fun Y ↦ accepts k f Y a) b := by
    unfold Can
    convert (hf a).1 using 2
    funext Y
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rfl
  exact (Can.const _).and ((hh _).and (hh _))

theorem accept_gate (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b) :
    Builds raw {(trial k m q f X).accept} (acceptCost w L b) := by
  let V := fun t Y ↦ ∃ z, valid k m q (accepts k f Y) X t z
  have hv (t : ℕ) : Can raw (V t) (L*(validity b+1)) := by
    rw [← choice_count]
    exact Can.some _ (valid_gate k X hf t)
  have ht := (Can.some (fun t : Fin w ↦ fun Y ↦ ¬V t.val Y) (fun t ↦ (hv t.val).neg)).neg
  rw [Fintype.card_fin] at ht
  have he (Y : Batch l) : (¬∃ t : Fin w, ¬ V t.val Y) ↔ ¬missing k m q (accepts k f Y) X := by
    simp only [V,missing,valid,Choice,Prod.exists,hit,not_exists]
  have hh := ht.iff he
  unfold Can at hh
  unfold acceptCost
  convert hh using 2
  funext Y
  apply Bool.eq_iff_iff.mpr
  simp [trial]

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
