import FormalProof4FHE.LWE.GSWOneCircularIntervalCeilingComparison

/-! # Equivalent game on the high digits of the interval key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCeiling
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open IntervalBits (loss)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## All-degrees security reduces to the most significant mask and response bits -/

section

variable (k : ℕ)
local notation "chars" => IntervalBits.loss k (width (FreeSet.index k))

noncomputable def fee := ((lower k).card:ℝ) * (2 * chars)

open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem tiny_fee : negligible (fun i ↦ ENNReal.ofReal (fee i)) := by
  have hh := OuterLWE.small (x := fun i ↦ OuterLWE.padding i (FreeSet.index i))
    (fun i ↦ Nat.le_mul_of_pos_right _ (by positivity))
  let P := (Tangent.Clique.Direct.Flip.Original.size + 1) * rowPolynomial * (Polynomial.X + 1)^2
  refine negligible_of_le ?_ (scaled P (negligible_ofReal_add hh hh))
  intro i
  have hc : (lower i).card ≤ P.eval i := by
    refine (Finset.card_le_univ _).trans ?_
    simp only [P,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
      rowPolynomial_eval,size_eq]
    rw [← mul_assoc]
    rfl
  apply ENNReal.ofReal_le_ofReal
  unfold fee loss
  rw [two_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by unfold Reduction.loss; positivity)

theorem choose (F : Observers) :
    ∃ p : ∀ i, HelperEntropy.Observation i → HelperEntropy.Observation i,
    (∀ i, Sets i (lower i) (p i)) ∧
    ∀ i, advantage (native i) (dimension i) (publicSamples i) (noise i) (F i) ≤
      advantage (native i) (dimension i) (publicSamples i) (noise i) (plug i (F i) (p i)) + fee i := by
  choose p hp ht using fun i ↦ many i (F i) (lower i) (Finset.Subset.refl _)
  exact ⟨p,hp,ht⟩

end

theorem reduce (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ p : ∀ i, HelperEntropy.Observation i → HelperEntropy.Observation i,
      (∀ i, Sets i (lower i) (p i)) → Small (fun i ↦ plug i (F i) (p i)) P →
        DigitSlice.Secure noise (fun i ↦ plug i (F i) (p i))) :
    DigitSlice.Secure noise F := by
  obtain ⟨p,hp,ht⟩ := choose F
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (ht i))
    (negligible_ofReal_add (h p hp (fun i ↦ size i (hf i) (hp i))) tiny_fee)

def Upper := ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
  (∀ i, High i (F i)) → DigitSlice.Secure noise F

theorem full_iff : Full ↔ Upper := by
  refine ⟨fun h P F hf _ ↦ h P F hf,fun h P F hf ↦ reduce P F hf ?_⟩
  intro p hp hs
  exact h P _ hs (fun i ↦ high i (F i) (hp i))

/-! ## Choosing the parity block after seeing low digits of the entire key -/

section

open ExteriorSeed (Adaptive)
open SeedBudget (localIndex localDepth globalDepth)
open LocalInterval (block Partition expand)
open ParityGrid (Place)
open SeedMeasurements (words)
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

def After (i : ℕ) (F : ViewObserver i) (R : ViewObserver i → Prop) :=
  ∀ p, Sets i (lower i) p → R (plug i F p)

theorem general (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, After i (F i) (ExteriorSeed.Admissible i)) :
    DigitSlice.Secure noise F := by
  refine reduce P F hf fun p hp hs ↦ ExteriorSeed.security hl P _ hs ?_
  filter_upwards [h] with i hi
  exact hi (p i) (hp i)

theorem local_block (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, After i (F i) fun G ↦ ∃ e : Partition i (localIndex i),
      Adaptive i e (block i e) (localDepth i) (words i) G) :
    DigitSlice.Secure noise F := by
  refine reduce P F hf fun p hp hs ↦ ExteriorSeed.local_block hl P _ hs ?_
  filter_upwards [h] with i hi
  exact hi (p i) (hp i)

theorem whole (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, After i (F i) fun G ↦
      ∃ (e : Partition i i) (ι : Place i (globalDepth i)),
        Adaptive i e (Finset.univ.map (expand i e ι)) (globalDepth i) (words i) G) :
    DigitSlice.Secure noise F := by
  refine reduce P F hf fun p hp hs ↦ ExteriorSeed.whole hl P _ hs ?_
  filter_upwards [h] with i hi
  exact hi (p i) (hp i)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCeiling
