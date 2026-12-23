import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectivePinned

/-! # Exact prediction probability and the full circular-security reduction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



local notation "M" => count k
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)
variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)



local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "Z" => matrixErrorSampler N M (narrow k)


open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (transformTranscript flip)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable (i : Fin (dimension k)) (c : Bool)

def predictBit (C : CType) (z : Fin D → R) (u : Secret k) : Bool :=
  if binaryEmbed u ᵥ* C = z then c else !c

noncomputable def predictionRate (L : Secret k → Finder k) :=
  expectation ($ᵗ CType) fun C ↦ expectation blind fun s ↦
    if predictBit k c C (binaryEmbed s ᵥ* C) (L s C) = s i then (1:ℝ) else 0

theorem bit_fair :
    (expectation blind fun s ↦ if (!c) = s i then (1:ℝ) else 0) = 1/2 := by
  let q := fun s : Secret k ↦ if (!c) = s i then (1:ℝ) else 0
  have h (s : Secret k) : q (Prediction.toggle i s) = 1 - q s := by
    cases c <;> cases hs : s i <;> norm_num [q,Prediction.toggle,hs]
  have he := Fintype.expect_equiv (Prediction.toggle i) (fun s ↦ 1-q s) q
    (fun s ↦ (h s).symm)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at he
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  change (𝔼 s, q s) = _
  linarith

theorem prediction_eq (L : Secret k → Finder k) :
    predictionRate k i c L = gainRate k i c L + 1/2 := by
  unfold predictionRate gainRate
  conv_rhs => rhs; rw [← expectation_const ($ᵗ CType) (1/2:ℝ)]
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext C
  rw [← bit_fair k i c,← expectation_add]
  apply congrArg (expectation _)
  funext s
  unfold predictBit
  by_cases h : binaryEmbed (L s C) ᵥ* C = binaryEmbed s ᵥ* C <;>
    cases c <;> cases hs : s i <;> norm_num [h]

noncomputable def pinnedRate :=
  experiment k I f tag P out (pinned k i c) (predictionRate k i c)

theorem pinned_eq : pinnedRate k I f tag P out i c = pinnedGain k I f tag P out i c + 1/2 := by
  simp only [pinnedRate,pinnedGain,experiment,prediction_eq,expectation_add,expectation_const]

noncomputable def incidentPrediction (T : Finset (Fin N)) :=
  pinnedRate k (incident k T) f (incident_affine k T).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2) i c

theorem bit_identity (T : Finset (Fin N)) :
    incidentBit k T f i = (incidentPrediction k f i false T - 1/2) +
      (incidentPrediction k f i true T - 1/2) := by
  unfold incidentBit bitDrop incidentPrediction
  rw [pinned_eq,pinned_eq,add_sub_cancel_right,add_sub_cancel_right]
  exact sub_eq_iff_eq_add.mpr (pinned_sum k _ _ _ _ _ i).symm

theorem prediction_upper (T : Finset (Fin N)) (B : Polynomial ℕ) (hf : Fits k f (B.eval k))
    (hr : T.card + k ≤ scale k ^ 5) :
    incidentPrediction k f i c T - 1/2 ≤ incidentGap k T f + independentBound k B := by
  rw [incidentPrediction,pinned_eq,add_sub_cancel_right]
  refine (pinned_upper k _ _ _ _ _ _ _).trans ?_
  let tag := (incident_affine k T).choose
  have hs := separate_bounds k (incident k T) f tag
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2) (by
      rw [Fintype.card_coe]; exact Affine.Digits.BinaryControls.card k T) hr B hf
  unfold incidentGap linkGap
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl hs.2)

variable (S : ∀ j, Finset (Fin (dimension j)))
    (hr : ∀ᶠ j in Filter.atTop, (S j).card + j ≤ scale j ^ 5)

include hr in
theorem circular_iff_prediction (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∀ (l : ∀ j, Fin (dimension j)) (d : Bool),
      negligible (fun j ↦ ENNReal.ofReal (incidentPrediction j (F j) (l j) d (S j) - 1/2)) := by
  constructor
  · intro h B F hf l d
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      ((circular_iff_link S hr hl).mp h B F hf) (independent_small hl B))
    filter_upwards [hr] with j hj
    exact ENNReal.ofReal_le_ofReal (prediction_upper j _ _ d _ B (hf j) hj)
  intro h
  apply (circular_iff_bit S hr hl).mpr
  intro B F hf l
  simp_rw [bit_identity]
  exact negligible_ofReal_add (h B F hf l false) (h B F hf l true)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
