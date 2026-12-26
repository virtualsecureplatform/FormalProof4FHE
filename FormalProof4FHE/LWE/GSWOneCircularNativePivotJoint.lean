import FormalProof4FHE.LWE.GSWOneCircularNativePivotCircuit

/-! # The joint law and the cost of disclosing a label -/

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

/-! ## The joint law of the normalized view and its selected bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Cells" => Finset (Fin (dimension k))
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1

local notation "Test" => HelperEntropy.Observation k → ProbComp Bool


local notation "PairTest" => StoredParity.Circuit.View k × Bits (dimension k) → ProbComp Bool

def both (A : Cells) (F : PairTest) : Test := fun X ↦ F (save (normal k A X),flags k A X.1)

theorem both_eq (A : Cells) (F : PairTest) :
    rawTest (F ∘ prepare k A) = both k A F := by
  funext X
  simp only [Function.comp_apply,liftObserver,prepare,both,unpack,readView_storeTranscript]

theorem average_both (A : Cells) (X : Obs) (F : PairTest) :
    (𝔼 w, Pr[= true | both k A F (change k A w X)].toReal) =
      𝔼 w, Pr[= true | atBits k A F w (save (clear k A (X + shift k A w)))].toReal := by
  refine Fintype.expect_equiv ((NativeUnit.involutive k (flags k A X.1)).toPerm _) _ _ fun w ↦ ?_
  let z := NativeUnit.switch k (flags k A X.1) w
  have he : flags k A (change k A w X).1 = restrict k A z := by
    funext i
    by_cases hi : i ∈ A
    · rw [restrict,ite_eq_left hi]
      exact flags_turn k A w X.1 i hi
    · simp only [flags,restrict,hi,ite_false]
  rw [both,normal_change,he]
  rfl

theorem replace_both (A : Cells) (Z : Obs) (s : Ks) (F : PairTest) :
    (𝔼 w, run (fresh k) s Z (both k A F ∘ change k A w)) =
      𝔼 w, run (fresh k) s Z (rawTest (NativePatch.applyTo k A w (wipe k A (atBits k A F w)))) := by
  simp only [run,score,PartialSearch.event]
  rw [← HelperEntropy.exchange,← HelperEntropy.exchange]
  refine congrArg (expectation _) (funext fun X ↦ ?_)
  simp only [Function.comp_apply,NativePatch.applyTo,NativeShift.shifted,wipe,liftObserver,
    unpack,readView_storeTranscript]
  exact average_both k A (X+Z) F

theorem both_at (A : Cells) (Z : Label) (s : Ks) (F : PairTest) :
    |law k Z s (F ∘ prepare k A) -
      𝔼 w, law k Z s (NativePatch.applyTo k A w (wipe k A (atBits k A F w)))| ≤ δ := by
  simp only [law,both_eq]
  rw [← replace_both,abs_sub_comm]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const
    (s := (Finset.univ : Finset Ks)) Finset.univ_nonempty (run (fresh k) s (Z s) (both k A F))]
  exact uniform_average _ _ (fun w ↦ change_bound k s (Z s) A w _)

theorem real_both (A : Cells) (F : PairTest) :
    |score realView (F ∘ prepare k A) -
      𝔼 w, score realView (NativePatch.applyTo k A w (wipe k A (atBits k A F w)))| ≤ δ := by
  simp only [← real_law]
  rw [Finset.expect_comm]
  exact uniform_average _ _ (fun s ↦ both_at k A mark s F)

theorem ideal_both (A : Cells) (H : PairTest) : score uniformView (H ∘ prepare k A) =
    𝔼 w, score uniformView (wipe k A (atBits k A H w)) := by
  rw [NativePublic.ideal_eq,both_eq]
  let F := fun X : Obs ↦ Pr[= true | both k A H X].toReal
  have he (w : Ks) : (𝔼 X, F X) = 𝔼 X, F (change k A w X) :=
    (Fintype.expect_equiv ((change_twice k A w).toPerm _) _ F fun _ ↦ rfl).symm
  have hc (w : Ks) :
      (𝔼 X : Obs, Pr[= true | atBits k A H w (save (clear k A (X+shift k A w)))].toReal) =
        score uniformView (wipe k A (atBits k A H w)) := by
    rw [NativePublic.ideal_eq]
    simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,liftObserver,wipe,unpack,readView_storeTranscript]
    exact Fintype.expect_equiv (Equiv.addRight (shift k A w)) _ _ fun _ ↦ rfl
  conv_lhs => simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  change (𝔼 X, F X) = _
  have hh : (𝔼 X, F X) = 𝔼 w, 𝔼 X, F (change k A w X) := by
    simp only [← he,Finset.expect_const Finset.univ_nonempty]
  rw [hh,Finset.expect_comm]
  have hw (X : Obs) : (𝔼 w, F (change k A w X)) =
      𝔼 w, Pr[= true | atBits k A H w (save (clear k A (X+shift k A w)))].toReal :=
    average_both k A X H
  simp only [hw]
  rw [Finset.expect_comm]
  simp only [hc]

theorem ideal_eq (A : Cells) (d : ViewObserver k) :
    score uniformView (read k A d) = score uniformView (wipe k A d) := by
  have he := ideal_both k A (fun Y ↦ d Y.1)
  change score uniformView (read k A d) = (𝔼 _ : Ks, score uniformView (wipe k A d)) at he
  rwa [Finset.expect_const Finset.univ_nonempty] at he

end

/-! ## Unrestricted processing of the remaining view with polynomially many labels -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Cells" => Finset (Fin (dimension k))
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1


local notation "PairTest" => StoredParity.Circuit.View k × Bits (dimension k) → ProbComp Bool

open NativePatch (applyTo cost masked applied)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Blocks := ∀ i, Finset (Fin (dimension i))
def Enough (A : Blocks) := ∀ᶠ i in atTop, NativePatch.size i ≤ (A i).card

noncomputable def error (A : Cells) (d : offer) (w : Ks) :=
  |score realView (applyTo k A w d) - score uniformView d|

theorem mean_error (A : Cells) (d : offer) : (𝔼 w, error k A d w) ≤ cost k A d := by
  apply Finset.expect_le_expect
  intro w _
  rw [error,applied]
  simpa only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] using
    Finset.abs_expect_le Finset.univ (fun s ↦ law k (masked k A w) s d - score uniformView d)

theorem worst_label {I : Type} [Fintype I] (A : Cells) (L : Ks → I) (f : I → offer) :
    ∃ i, (𝔼 w, error k A (f (L w)) w) ≤ (Fintype.card I:ℝ) * cost k A (f i) := by
  have : Nonempty I := ⟨L (fun _ ↦ false)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ cost k A (f i))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  calc
    _ ≤ 𝔼 w, ∑ j : I, error k A (f j) w :=
        Finset.expect_le_expect (fun w _ ↦ Finset.single_le_sum
          (f := fun j ↦ error k A (f j) w) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (L w)))
    _ = ∑ j : I, 𝔼 w, error k A (f j) w := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _ : I, cost k A (f i) :=
        Finset.sum_le_sum (fun j hj ↦ (mean_error k A (f j)).trans (hi j hj))
    _ = _ := by simp

def see {I : Type} (L : Ks → I) (d : I → offer) : PairTest :=
  fun Y ↦ d (L Y.2) Y.1

theorem label_bound {I : Type} [Fintype I] (A : Cells) (L : Ks → I) (d : I → offer) :
    ∃ i, |score realView (see k L d ∘ prepare k A) -
      score uniformView (see k L d ∘ prepare k A)| ≤ δ + (Fintype.card I:ℝ) * cost k A (wipe k A (d i)) := by
  obtain ⟨i,hi⟩ := worst_label k A (L ∘ restrict k A) (wipe k A ∘ d)
  refine ⟨i,(abs_sub_le _ _ _).trans (add_le_add (real_both k A _) ?_)⟩
  rw [ideal_both,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans hi

theorem unit_loss : negligible (fun i ↦ ENNReal.ofReal
    (Reduction.loss (count i) (wideRadius i) (retries i) 1)) := by
  simpa only [Polynomial.eval_one] using NativeMeasure.loss_small 1

theorem labels (hl : Hard dimension) (A : Blocks) (ha : Enough A) {I : ℕ → Type}
    [∀ i, Fintype (I i)] (C : Polynomial ℕ) (hc : ∀ᶠ i in atTop, Fintype.card (I i) ≤ C.eval i)
    (L : ∀ i, Bits (dimension i) → I i) (P : Polynomial ℕ) (d : ∀ i, I i → ViewObserver i)
    (hd : NativeMeasure.Budget P d) :
    negligible (fun i ↦ ENNReal.ofReal |score (GSWOneCircular.real (native i) (dimension i)
      (publicSamples i) (fresh i)) (see i (L i) (d i) ∘ prepare i (A i)) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
        (see i (L i) (d i) ∘ prepare i (A i))|) := by
  choose a h using fun i ↦ label_bound i (A i) (L i) (d i)
  have he := NativePatch.secure hl P (fun i ↦ wipe i (A i) (d i (a i)))
    (fun i ↦ wipe_size i (A i) (hd i _)) A ha
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add unit_loss (scaled C he))
  filter_upwards [hc] with i hi
  refine ENNReal.ofReal_le_ofReal ((h i).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ?_)))
  exact Finset.expect_nonneg (fun _ _ ↦ Finset.expect_nonneg (fun _ _ ↦ abs_nonneg _))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePivot
