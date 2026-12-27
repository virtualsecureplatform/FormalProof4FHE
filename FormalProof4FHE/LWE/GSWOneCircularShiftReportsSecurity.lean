import FormalProof4FHE.LWE.GSWOneCircularShiftReportsChoice

/-! # Adaptive disclosure on the shifted and original keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftReports
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open SharedShift (Reads Stable loss restricted loss_eq observed shared baseline view gap independent
  Reader Layout SmallAt Enough undo undo_size score_undo baseline_undo upper_gap random_bound
  small all_ok small_ok)

/-! ## Polynomial average cost for the two distributions -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

variable {l : ℕ → ℕ}
theorem budget_bound (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : ℕ → ℕ) (hh : Enough d h) (P H B : Polynomial ℕ)
    (D : Reader l)
    (hr : ∀ᶠ i in atTop, Budget i (h i) (H.eval i) (P.eval i) ↑(B.eval i : ℕ) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal |shared i (L i) (D i) - SharedShift.baseline i (D i)|) := by
  obtain ⟨ε,hε,he⟩ := RowSwap.price d hd hl (queryPoly P) H
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul
      (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible) B)
  filter_upwards [he,hh,hr] with i hi ht hx
  have h := ENNReal.ofReal_le_ofReal (total i P hi.2 hi.1 (L i) ht _ (D i) hx)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at h
  exact h

theorem simultaneous (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : ℕ → ℕ) (hh : Enough d h) (P T B : Polynomial ℕ)
    (D : Reader l) (hD : SmallAt P D)
    (hr : ∀ᶠ i in atTop, ReadsAfter i (h i) (T.eval i) ↑(B.eval i : ℕ) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal |shared i (L i) (D i) - SharedShift.baseline i (D i)|) := by
  apply budget_bound d hd hl L h hh (P+T+1) 1 B D
  filter_upwards [hr] with i hi
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact budget_of_reader i (D i) (hD i) hi

theorem joint (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (hL : Enough d l) (h : ℕ → ℕ) (hh : Enough d h) (P T B : Polynomial ℕ)
    (D : Reader l) (hD : SmallAt P D)
    (hr : ∀ᶠ i in atTop, ReadsAfter i (h i) (T.eval i) ↑(B.eval i : ℕ) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (SharedShift.gap i (L i) (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (upper_gap i _ _))
    (negligible_ofReal_add (simultaneous d hd hl L h hh P T B D hD hr)
      (random_bound d hd hl L hL P D hD))

end

/-! ## Adaptive disclosure applied to the unmodified stored key -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

variable {l : ℕ → ℕ}
theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : ℕ → ℕ) (hh : Enough d h) (P T H B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, Budget i (h i) (H.eval i) (T.eval i) ↑(B.eval i : ℕ)
      (undo i (L i) (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  have ht := budget_bound d hd hl L h hh T H B (fun i ↦ undo i (L i) (D i)) hr
  simp only [score_undo,baseline_undo] at ht
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add ht (NativeFlip.zero_to_ideal (raise_dimension hd hl) P D hD))

theorem read_original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : ℕ → ℕ) (hh : Enough d h) (P T B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ReadsAfter i (h i) (T.eval i) ↑(B.eval i : ℕ) (undo i (L i) (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original d hd hl L h hh P (queryPoly P+T+1) 1 B D hD
  filter_upwards [hr] with i hi
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact budget_of_reader i _ (undo_size i P _ _ (hD i)) hi

theorem linear_joint (hl : Hard twoWidths) (P T B : Polynomial ℕ)
    (D : Reader dimension) (hD : SmallAt P D)
    (hr : ∀ᶠ i in atTop, ReadsAfter i (small i) (T.eval i) ↑(B.eval i : ℕ) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (SharedShift.gap i (SharedShift.all i) (D i))) :=
  joint twoWidths twoWidths_fits hl SharedShift.all all_ok small small_ok P T B D hD hr

theorem linear_original (hl : Hard twoWidths) (P T B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ReadsAfter i (small i) (T.eval i) ↑(B.eval i : ℕ)
      (undo i (SharedShift.all i) (D i))) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  ⟨(PrecisionGates.twoWidths_family hl).1,
    read_original twoWidths twoWidths_fits hl SharedShift.all small small_ok P T B D hD hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftReports
