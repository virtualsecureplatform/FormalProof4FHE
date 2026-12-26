import FormalProof4FHE.LWE.GSWOneCircularNativePivotJoint

/-! # Security after normalization and an equivalent game for the full key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePivot
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)
open NativeMeasure (law real_law zero_law)
open NativeShift (shift_ideal)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativePatch (patch put)
open NativeOrientation (pivot select)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Security in the original real versus zero game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1


local notation "PairTest" => StoredParity.Circuit.View k × Bits (dimension k) → ProbComp Bool

open NativePatch (applyTo)
open NativeShift (shifted_gates)

def fixed (A : Cells) (F : PairTest) (w : Ks) : offer :=
  applyTo k A w (wipe k A (atBits k A F w))

theorem zero_both (A : Cells) (F : PairTest) :
    |score zeroView (F ∘ prepare k A) - 𝔼 w, score zeroView (fixed k A F w)| ≤ δ := by
  simp only [← zero_law]
  rw [Finset.expect_comm]
  exact uniform_average _ _ (fun s ↦ both_at k A 0 s F)

theorem worst_zero (A : Cells) (F : PairTest) :
    ∃ w, |score zeroView (F ∘ prepare k A) - score uniformView (F ∘ prepare k A)| ≤
      δ + |score zeroView (fixed k A F w) - score uniformView (fixed k A F w)| := by
  have he : score uniformView (F ∘ prepare k A) = 𝔼 w, score uniformView (fixed k A F w) := by
    simp only [fixed,NativePatch.applyTo,shift_ideal,ideal_both]
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun w ↦ |score zeroView (fixed k A F w) - score uniformView (fixed k A F w)|)
    Finset.univ_nonempty
  refine ⟨w,(abs_sub_le _ _ _).trans (add_le_add (zero_both k A _) ?_)⟩
  rw [he,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty hw)

theorem zero_secure (hl : Hard dimension) (A : Blocks) (P : Polynomial ℕ)
    (F : NativeOrientation.PairTest)
    (hf : ∀ i w, Mixture (StoredParity.Circuit.wires i) (atBits i (A i) (F i) w) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |score (GSWOneCircular.zero (native i) (dimension i)
      (publicSamples i) (fresh i)) (F i ∘ prepare i (A i)) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
        (F i ∘ prepare i (A i))|) := by
  choose w hw using fun i ↦ worst_zero i (A i) (F i)
  have hh := NativeFlip.zero_to_ideal hl (queryPoly P) (fun i ↦ fixed i (A i) (F i) (w i))
    (fun i ↦ shifted_gates i P _ (wipe_size i (A i) (hf i (w i))) (shift i (A i) (w i)))
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hw i))
    (negligible_ofReal_add unit_loss hh)

/-- The label can be an arbitrary function of the selected bits. Only
the circuit that receives its value is subject to a size bound. -/
theorem label_secure (hl : Hard dimension) (A : Blocks) (ha : Enough A) {I : ℕ → Type}
    [∀ i, Fintype (I i)] (C : Polynomial ℕ) (hc : ∀ᶠ i in atTop, Fintype.card (I i) ≤ C.eval i)
    (L : ∀ i, Bits (dimension i) → I i) (P : Polynomial ℕ) (d : ∀ i, I i → ViewObserver i)
    (hd : NativeMeasure.Budget P d) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (see i (L i) (d i) ∘ prepare i (A i)))) := by
  have he := zero_secure hl A P (fun i ↦ see i (L i) (d i))
    (fun i w ↦ hd i (L i (restrict i (A i) w)))
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (negligible_ofReal_add (labels hl A ha C hc L P d hd) he)
  rw [abs_sub_comm (score (GSWOneCircular.zero _ _ _ _) _)]
  exact abs_sub_le _ _ _

theorem read_secure (hl : Hard dimension) (A : Blocks) (ha : Enough A) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (read i (A i) (d i)))) :=
  label_secure hl A ha (I := fun _ ↦ Unit) 1 (by simp) (fun _ _ ↦ ()) P
    (fun i _ ↦ d i) (fun i _ ↦ hd i)

end

/-! ## The remaining joint independence game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Cells" => Finset (Fin (dimension k))


local notation "PairTest" => StoredParity.Circuit.View k × Bits (dimension k) → ProbComp Bool

open NativeOrientation (Efficient Secure prepend)
open NativePatch (first first_enough)

noncomputable def independent (A : Cells) (F : PairTest) :=
  𝔼 w, score realView (read k A (atBits k A F w))

noncomputable def gap (A : Cells) (F : PairTest) :=
  |score realView (F ∘ prepare k A) - independent k A F|

theorem worst_independent (A : Cells) (F : PairTest) :
    ∃ w, |independent k A F - score uniformView (F ∘ prepare k A)| ≤
      |score realView (read k A (atBits k A F w)) - score uniformView (read k A (atBits k A F w))| := by
  have he : score uniformView (F ∘ prepare k A) =
      𝔼 w, score uniformView (read k A (atBits k A F w)) := by
    simp only [ideal_eq,ideal_both]
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun w ↦ |score realView (read k A (atBits k A F w)) - score uniformView (read k A (atBits k A F w))|)
    Finset.univ_nonempty
  refine ⟨w,?_⟩
  rw [independent,he,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty hw)

theorem independent_secure (hl : Hard dimension) (A : Blocks) (ha : Enough A)
    {P : Polynomial ℕ} {F : NativeOrientation.PairTest} (hf : Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal |independent i (A i) (F i) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
        (F i ∘ prepare i (A i))|) := by
  choose w hw using fun i ↦ worst_independent i (A i) (F i)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hw i))
    (labels hl A ha (I := fun _ ↦ Unit) 1 (by simp) (fun _ _ ↦ ()) P
      (fun i _ ↦ atBits i (A i) (F i) (w i)) (fun i _ ↦ atBits_size i _ (hf i) (w i)))

theorem gap_close (hl : Hard dimension) (A : Blocks) (ha : Enough A)
    {P : Polynomial ℕ} {F : NativeOrientation.PairTest} (hf : Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal |advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (F i ∘ prepare i (A i)) - gap i (A i) (F i)|) := by
  have he := zero_secure hl A P F (fun i w ↦ atBits_size i _ (hf i) w)
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (negligible_ofReal_add (independent_secure hl A ha hf) he)
  rw [gap,advantage,ProbComp.boolDistAdvantage]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  change |score (GSWOneCircular.real _ _ _ _) _ - score (GSWOneCircular.zero _ _ _ _) _ -
    (score (GSWOneCircular.real _ _ _ _) _ - independent i (A i) (F i))| ≤ _
  rw [sub_sub_sub_cancel_left,abs_sub_comm (score (GSWOneCircular.zero _ _ _ _) _)]
  exact abs_sub_le _ _ _

theorem roundtrip_advantage (A : Cells) (d : offer) :
    advantage g N pub (fresh k) ((d ∘ finish k A) ∘ prepare k A) =
      advantage g N pub (fresh k) d := by
  have he : rawTest ((d ∘ finish k A) ∘ prepare k A) = rawTest d := by
    funext X
    simp only [liftObserver,Function.comp_apply,roundtrip]
  change |score realView _ - score zeroView _| = |score realView d - score zeroView d|
  rw [← real_law,← zero_law,← real_law,← zero_law]
  simp only [law,he]

/-- In both games the key is a genuine fresh self-encryption. Only the
low bits supplied alongside its normalized form change. -/
theorem circular_iff (hl : Hard dimension) (A : Blocks) (ha : Enough A) :
    Circular ↔ Secure (fun i ↦ gap i (A i)) := by
  constructor
  · intro h P F hf
    have hh : Small (fun i ↦ F i ∘ prepare i (A i)) (charge + P) := by
      intro i
      rw [Polynomial.eval_add]
      exact prepend (hf i) (prepare_size i _)
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (h _ _ hh) (gap_close hl A ha hf))
    linarith [neg_le_abs (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (F i ∘ prepare i (A i)) - gap i (A i) (F i))]
  · intro h P d hd
    have hh : Efficient (charge + P) (fun i ↦ d i ∘ finish i (A i)) := by
      intro i
      rw [Polynomial.eval_add]
      exact prepend (hd i) (finish_size i _)
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (h _ _ hh) (gap_close hl A ha hh))
    rw [roundtrip_advantage]
    linarith [le_abs_self (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (d i) - gap i (A i) (d i ∘ finish i (A i)))]

theorem circular_iff_first (hl : Hard dimension) :
    Circular ↔ Secure (fun i ↦ gap i (first i)) := circular_iff hl first first_enough

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePivot
