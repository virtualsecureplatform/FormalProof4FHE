import FormalProof4FHE.LWE.GSWOneCircularPackedRangeOrder

/-! # The larger interaction order and the full comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedRange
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
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)
open NativeTriangle (per)

open CliquePacking (scoreGap)
open Interaction (Groups)
open PackingDegree (Expansion Approximates profile)

open Switch.Slice.Partial.Graph.Owners.Combined.Active renaming size_eq → dimension_eq

/-! ## The remaining signed interactions at the larger order -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem uniform (hl : regular) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧ ∀ i, 0 ≤ ε i ∧
      SparseSigns.Bound i (P.eval i) (ε i) := by
  obtain ⟨δ,hd,hc⟩ := SparseSigns.uniform hl P
  refine ⟨fun i ↦ max (δ i) 0,?_,fun i ↦ ⟨le_max_right _ _,?_⟩⟩
  · convert hd using 1
    funext i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_eq_left bot_le
  intro T hT J hJ h ht a z v F hf
  exact (hc i ht a z v F hf).trans (le_max_left _ _)

theorem twice {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (2 * ε i)) := by
  simpa only [two_mul] using negligible_ofReal_add he he

theorem decay {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((parameter i:ℝ)^8 * ε i)) := by
  refine negligible_of_le ?_ (scaled (((Polynomial.X+1)^5)^8) he)
  intro i
  rw [ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one]
  exact_mod_cast Nat.pow_le_pow_left (upper i) 8

abbrev Signs := ∀ i, Fin (blocks i) → Finset (Fin (dimension i)) → Bits (dimension i)

noncomputable def tail (a : Signs) (F : Observers) (i : ℕ) :=
  |remainder (parameter i) (profile i (a i) (scoreGap i (F i)) 0)|

theorem compiled (hl : regular) (a : Signs) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P) : DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (tail a F i)) := by
  obtain ⟨ε,he,hu⟩ := uniform hl P
  have hb := IntervalTriangle.zero_private hl P F hf
  have hc (i : ℕ) (hi : Ready i) :=
    PackedBlend.comparison i (enough i hi) le_rfl (allowance i hi)
      (hu i).2 (hu i).1 (a i) (hf i)
  unfold DigitSlice.Secure tail
  constructor
  · intro hn
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (twice (negligible_ofReal_add hn hb)) (decay he))
    filter_upwards [ready] with i hi
    exact ENNReal.ofReal_le_ofReal (hc i hi).2
  intro hn
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hb
    (twice (negligible_ofReal_add hn (decay he))))
  filter_upwards [ready] with i hi
  exact ENNReal.ofReal_le_ofReal (hc i hi).1

theorem full_iff (hl : regular) (a : Signs) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (tail a F i)) :=
  ⟨fun h P F hf ↦ (compiled hl a P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl a P F hf).mpr (h P F hf)⟩

end

/-! ## Security with superlinear support per summand -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem sequence (hl : regular) (a : Signs) {η : ℕ → ℝ}
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) (P : Polynomial ℕ) (F : Observers)
    (hf : Small F P)
    (hp : ∀ᶠ i in atTop, ∃ g : Groups (blocks i) → ℝ,
      PackedBlend.Reproduced (parameter i) g ∧
      ∀ S, |profile i (a i) (scoreGap i (F i)) 0 S - g S| ≤ η i) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,hu⟩ := uniform hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (IntervalTriangle.zero_private hl P F hf)
    (negligible_ofReal_add hη (twice (decay (negligible_ofReal_add he hη)))))
  filter_upwards [ready,hp] with i hi hh
  obtain ⟨g,hg,hc⟩ := hh
  have hs := allowance i hi
  have ht := PackedBlend.bound (enough i hi) le_rfl _ _ (hu i).1
    (PackedBlend.selected i hs (hu i).2 (a i) (hf i) 0) hg hc
  erw [PackingDegree.origin i hs (a i) (scoreGap i (F i)) 0] at ht
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.mp
    ((le_abs_self _).trans (PackingDegree.reference i (F i)))).trans (add_le_add le_rfl ht))

variable {r : ℕ → ℕ}

theorem approximate (hl : regular) (hr : ∀ᶠ i in atTop, r i ≤ capacity i)
    {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hp : ∀ᶠ i in atTop, Approximates i (r i) (scoreGap i (F i)) (η i)) :
    DigitSlice.Secure noise F := by
  let a : Signs := fun _ _ _ _ ↦ true
  refine sequence hl a hη P F hf ?_
  filter_upwards [ready,hr,hp] with i hi ht hh
  obtain ⟨G,hG,hc⟩ := hh
  refine ⟨_,PackedBlend.expand i hG ht (a i) 0,fun S ↦ ?_⟩
  rw [profile,profile,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le
    (CliquePacking.supply i (by simpa using allowance i hi)) fun _ _ ↦ hc _)

theorem security (hl : regular) (hr : ∀ᶠ i in atTop, r i ≤ capacity i)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hp : ∀ᶠ i in atTop, Expansion i (r i) (scoreGap i (F i))) :
    DigitSlice.Secure noise F := by
  refine approximate hl hr (η := fun _ ↦ 0) ?_ P F hf ?_
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact hp.mono fun _ hh ↦ ⟨_,hh,by simp⟩

theorem family (hl : regular) (p : ℕ)
    (hr : ∀ᶠ i in atTop, r i ^ (2*(p+1)) ≤ (span i)^p) :
    Operational.Reusable noise ∧ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      (∀ᶠ i in atTop, Expansion i (dimension i * r i) (scoreGap i (F i))) →
        DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,security hl (many p hr)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedRange
