import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateHits

/-! # Testing the first successful pair and its separation -/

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


def winCost {β : Type} [CommSemiring β] (v a : β) :=
  validity a + (v*(validity a+0+1+1)+1)+1

def gapCost {β : Type} [CommSemiring β] (v a : β) :=
  v*(winCost v a+0+1+1) + (v*(winCost v a+1)+1+0+1)+1

theorem wins_gate (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (z : Choice m q) :
    Can raw (fun Y ↦ wins k m q (accepts k f Y) X t z) (winCost L b) := by
  let Rk := Fintype.equivFin (Choice m q)
  have ht := (Can.some (fun y Y ↦ valid k m q (accepts k f Y) X t y ∧ ¬Rk z ≤ Rk y)
    (fun y ↦ (valid_gate k X hf t y).and (Can.const _))).neg
  rw [← choice_count]
  apply ((valid_gate k X hf t z).and ht).iff
  intro Y
  simp [wins,Rk]

theorem gap_gate (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (P : ℕ → Prop) :
    Can raw (fun Y ↦ P (gap k m q (accepts k f Y) X t)) (gapCost L b) := by
  let W := fun z Y ↦ wins k m q (accepts k f Y) X t z
  have hh := Can.some (fun z Y ↦ W z Y ∧ P (z.2.2.val - z.2.1.val))
    (fun z ↦ (wins_gate k X hf t z).and (Can.const _))
  have hu := (Can.some W (wins_gate k X hf t)).neg
  rw [choice_count] at hh hu
  apply (hh.or (hu.and (Can.const (P 1)))).iff
  intro Y
  by_cases hx : ∃ z, W z Y
  · obtain ⟨z,hz⟩ := hx
    have he (y) : W y Y ↔ y = z :=
      ⟨fun hy ↦ unique k m q _ X t y z hy hz,fun h ↦ h.symm ▸ hz⟩
    rw [(selected k m q _ X (answers k f Y) t z hz).1]
    simp [he]
  simp only [W] at hx ⊢
  simp [gap,not_exists.mp hx]

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
