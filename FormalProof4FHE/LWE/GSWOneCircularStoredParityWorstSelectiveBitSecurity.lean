import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveBitPath

/-! # One residual-secret bit suffices for the full circular-security comparison -/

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

open IntervalCover.Circuit.Gates (gatePoly)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (T : Finset (Fin (dimension k))) (f : Guess k)

noncomputable def incidentBit (i : Fin N) :=
  bitDrop k (incident k T) f (incident_affine k T).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2) i

noncomputable def independentBound (B : Polynomial ℕ) :=
  (1/2:ℝ)^k + peak k ((feedPoly+B).eval k)

theorem independent_small (hl : Hard depth) (B : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (independentBound j B)) :=
  negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (peak_small hl _)

theorem incident_steps (B : Polynomial ℕ) (hf : Fits k f (B.eval k))
    (hr : T.card + k ≤ scale k ^ 5) :
    (∀ i, incidentBit k T f i ≤ incidentGap k T f + independentBound k B) ∧
    ∃ (g : Guess k) (i : Fin N), Fits k g ((gatePoly 0 B + 1).eval k) ∧
      incidentGap k T f ≤ independentBound k B +
        (N:ℝ)*(max 0 (incidentBit k T g i)+2*rotationLoss k B) := by
  let I := incident k T
  let tag := (incident_affine k T).choose
  let P := fun u : Affine.Digits.BinaryControls.menu k T ↦ (Affine.genuine k).1 + u.val.1
  let out := fun u : Affine.Digits.BinaryControls.menu k T ↦ u.val.2
  have hs := separate_bounds k I f tag P out (by
    rw [Fintype.card_coe]; exact Affine.Digits.BinaryControls.card k T) hr B hf
  have hl : 0 ≤ linked k I f tag P out := verify_nonneg k I f tag P out id
  constructor
  · intro i
    change linked k I f tag P out - experiment k I f tag P out (switchBit k i) (verifyRate k) ≤
      |linked k I f tag P out - separate k I f tag P out| + independentBound k B
    unfold independentBound
    linarith only [hs.2,verify_nonneg k I f tag P out (switchBit k i),
      le_abs_self (linked k I f tag P out - separate k I f tag P out)]
  obtain ⟨g,i,hg,h⟩ := bit_worst k I f tag P out B hf
  refine ⟨g,i,hg,?_⟩
  change |linked k I f tag P out - separate k I f tag P out| ≤
    independentBound k B + (N:ℝ)*(max 0 (bitDrop k I g tag P out i)+2*rotationLoss k B)
  have hn : 0 ≤ (N:ℝ)*(max 0 (bitDrop k I g tag P out i)+2*rotationLoss k B) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num)
      ((abs_nonneg _).trans (rotate_verify k I f tag P out B hf (fun _ ↦ false) id))))
  unfold independentBound
  rw [abs_le]
  constructor <;> linarith only [hs.1,hs.2,hl,h,hn]

variable (S : ∀ j, Finset (Fin (dimension j)))
    (hr : ∀ᶠ j in Filter.atTop, (S j).card + j ≤ scale j ^ 5)

include hr in
theorem circular_iff_bit (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∀ i : ∀ j, Fin (dimension j),
      negligible (fun j ↦ ENNReal.ofReal (incidentBit j (S j) (F j) (i j))) := by
  rw [circular_iff_link S hr hl]
  constructor
  · intro h B F hf i
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h B F hf) (independent_small hl B))
    filter_upwards [hr] with j hj
    exact ENNReal.ofReal_le_ofReal ((incident_steps j (S j) _ B (hf j) hj).1 (i j))
  intro h B F hf
  have ha (j : ℕ) : ∃ (g : Guess j) (i : Fin (dimension j)),
      Fits j g ((gatePoly 0 B + 1).eval j) ∧
      ((S j).card + j ≤ scale j ^ 5 → incidentGap j (S j) (F j) ≤ independentBound j B +
        (dimension j:ℝ)*(max 0 (incidentBit j (S j) g i)+2*rotationLoss j B)) := by
    by_cases he : (S j).card + j ≤ scale j ^ 5
    · obtain ⟨g,i,hg,hb⟩ := (incident_steps j (S j) _ B (hf j) he).2
      exact ⟨g,i,hg,fun _ ↦ hb⟩
    have hn := (show 0 < depth j by unfold depth scale; positivity).trans_le (depth_le j)
    exact ⟨fun _ _ ↦ false,⟨0,hn⟩,fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le _),
      fun hx ↦ (he hx).elim⟩
  choose G i hg hb using ha
  have ht : negligible (fun j ↦ ENNReal.ofReal (max 0 (incidentBit j (S j) (G j) (i j)))) := by
    refine negligible_of_le ?_ (h _ G hg i)
    intro j
    simp [ENNReal.ofReal_max]
  have hu := negligible_ofReal_add (rotation_small hl B) (rotation_small hl B)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (independent_small hl B)
    (scaled Tangent.Clique.Direct.Flip.Original.size (negligible_ofReal_add ht hu)))
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [Tangent.Clique.Direct.Flip.Original.size_eq,← two_mul]
  exact hb j hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
