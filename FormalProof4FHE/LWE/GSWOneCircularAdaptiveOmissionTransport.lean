import FormalProof4FHE.LWE.GSWOneCircularMaskAverageSecurity

/-! # Transport of fresh observations on a subset of the masks -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveOmission

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Sketch (accept)
open NativeHints (proxy_body erase_lower)

/-! ## Changing a uniform draw on a subset of inputs -/

section

variable {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] (e : I → I)
    (hi : Set.InjOn e {i | ¬ p i})
    (f g : I → ℝ) (he : ∀ i, ¬ p i → f i = g (e i))

include hi he

theorem inject (hf : ∀ i, f i ≤ 1) (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i, f i) - (𝔼 i, if p i then (1:ℝ) else 0) ≤ 𝔼 i, g i := by
  rw [← Finset.expect_sub_distrib]
  let U := Finset.univ.filter fun i ↦ ¬ p i
  have hh : Set.InjOn e ↑U := hi.mono fun i h ↦ (Finset.mem_filter.mp h).2
  refine le_trans (b := 𝔼 i, if ¬ p i then f i else 0) ?_ ?_
  · refine Finset.expect_le_expect fun i _ ↦ ?_
    by_cases h : p i
    · simp [h,hf]
    simp [h]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← Finset.sum_filter]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_injOn e hh (Finset.subset_univ _)
    (fun i h ↦ (he i (Finset.mem_filter.mp h).2).le) (fun i _ _ ↦ hg i)) (by positivity)

theorem both [Nonempty I] (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    |(𝔼 i, f i) - 𝔼 i, g i| ≤ 𝔼 i, if p i then (1:ℝ) else 0 := by
  have h₁ := inject p e hi f g he (fun i ↦ (hf i).2) (fun i ↦ (hg i).1)
  have h₂ := inject p e hi (fun i ↦ 1-f i) (fun i ↦ 1-g i)
    (fun i h ↦ by rw [he i h]) (fun i ↦ sub_le_self _ (hf i).1) (fun i ↦ sub_nonneg.mpr (hg i).2)
  rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end

/-! ## Moving a response into the masks with an input-dependent choice -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)

def sample (s : Ks) (v : Y) (A : Mask) : obs := (A,binaryEmbed s ᵥ* A + v)

/-- On each successful input the correction survives the change it specifies. -/
def Stable (D : offer) (s : Ks) (v : Y) (p : View → Prop) (B : View → Mask) :=
  ∀ X : obs, ¬ p (save X) →
    let C := B (save X)
    binaryEmbed s ᵥ* C = v ∧ B (save (X - (C,0))) = C ∧
      test k D X = test k D (X - (C,0))

theorem unit (D : offer) (X : obs) : 0 ≤ test k D X ∧ test k D X ≤ 1 := by
  unfold test
  exact ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one⟩

theorem moved (s : Ks) (u v : Y) (A B : Mask) (h : binaryEmbed s ᵥ* B = v) :
    sample k s (u+v) (A-B) = sample k s u A - (B,0) := by
  rw [sample,sample,Prod.mk_sub_mk,sub_zero,vecMul_sub,h]
  exact Prod.ext rfl (by dsimp; abel)

theorem fixed {D : offer} {s : Ks} {v : Y} {p : View → Prop} [DecidablePred p]
    {B : View → Mask} (h : Stable k D s v p B) (u : Y) :
    |(𝔼 A, test k D (sample k s u A)) - 𝔼 A, test k D (sample k s (u+v) A)| ≤
      𝔼 A, if p (save (sample k s u A)) then (1:ℝ) else 0 := by
  let C (A : Mask) := B (save (sample k s u A))
  let e (A : Mask) := A-C A
  let bad (A : Mask) := p (save (sample k s u A))
  have he (A : Mask) (ha : ¬ bad A) :
      B (save (sample k s (u+v) (e A))) = C A ∧
        test k D (sample k s u A) = test k D (sample k s (u+v) (e A)) := by
    obtain ⟨hh,hb,ht⟩ := h _ ha
    rw [show e A = A-C A from rfl,moved k s u v A _ hh]
    exact ⟨hb,ht⟩
  refine both (fun A ↦ p (save (sample k s u A))) e ?_ _ _
    (fun A ha ↦ (he A ha).2) (fun _ ↦ unit k _ _) (fun _ ↦ unit k _ _)
  intro A ha T ht heq
  have hh : C A = C T := by rw [← (he A ha).1,← (he T ht).1,heq]
  change A-C A = T-C T at heq
  rw [hh] at heq
  exact sub_left_inj.mp heq

noncomputable def rate (D : offer) (s : Ks) (v : Y) :=
  𝔼 A, test k D (sample k s v A)

theorem average (D : offer) (s : Ks) (v : Y) :
    adj D s v = expectation Tape (fun u ↦ rate k D s (v+u)) := by
  rw [NativeHints.body_formula]
  simp only [NativeHints.trial,PartialSearch.event,rate,test,sample,add_assoc]
  unfold expectation
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_expect _ _ _ |>.symm

def flag (p : View → Prop) [DecidablePred p] : offer :=
  fun v ↦ pure (decide (p v))

theorem transport {D : offer} {s : Ks} {v : Y} {p : View → Prop} [DecidablePred p]
    {B : View → Mask} (h : Stable k D s v p B) (u : Y) :
    |adj D s (u+v) - adj D s u| ≤ adj (flag k p) s u := by
  rw [abs_sub_comm,average,average,average]
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [add_right_comm u v x]
  refine (fixed k h (u+x)).trans_eq ?_
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  simp [test,flag]
  split <;> simp

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveOmission
