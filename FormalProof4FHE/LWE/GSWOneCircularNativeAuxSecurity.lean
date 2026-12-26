import FormalProof4FHE.LWE.GSWOneCircularNativeAuxSplice
import FormalProof4FHE.LWE.GSWOneCircularNativeHintsGroupMap

/-! # Choosing the observer after seeing all columns with affine signal -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAux
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Affine.Digits

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)
local notation "Q" => StoredParity.signal (native k) pub

theorem spliced (h : Fin M → Bool) (d : ViewObserver k) (s t : Ks) (v : Y) :
    observeBody k (second k (combined k h d) s t) s v =
      observeBody k d s (mix k h (gadgetBlock k *ᵥ message k t s) v) := by
  rw [← pair_law]
  unfold observeBody Extrapolate.score
  rw [PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext y
  rw [observed,observe_body]
  rfl

theorem select_actual (s : Ks) :
    mix k (active k) (Q s) (binaryEmbed s ᵥ* (Affine.genuine k).1) = Q s := by
  have he := congrArg Prod.snd (Affine.split_signal k (s,0))
  change Q s = binaryEmbed s ᵥ* (Affine.genuine k).1 + 0 + Affine.cross k s at he
  rw [add_zero] at he
  funext j
  cases hj : active k j
  · simp only [mix,hj,Bool.false_eq_true,ite_false]
    exact ((congrFun he j).trans (by simp [inactive k s j hj])).symm
  simp [mix,hj]

def affineColumns (h : Fin M → Bool) (A : Mask) : Mask := mixedMask k h 0 A

theorem select_blank (h : Fin M → Bool) (s : Ks) (A : Mask) :
    mix k h (gadgetBlock k *ᵥ message k (blank k) s) (binaryEmbed s ᵥ* A) =
      binaryEmbed s ᵥ* affineColumns k h A := by
  have hm : message k (blank k) s = 0 := by
    funext i
    simp [message,blank]
  rw [hm,mulVec_zero]
  funext j
  cases b : h j <;> simp [mix,affineColumns,mixedMask,b,vecMul,dotProduct]

noncomputable def afterAffine (d : ViewObserver k) : Observer k :=
  combined k (active k) d

theorem after_actual (d : ViewObserver k) (s : Ks) :
    decision k (afterAffine k d) s
      (NativeHints.translated k s (-(Affine.genuine k).1,0)) =
    |observe k d s s -
      observeBody k d s (binaryEmbed s ᵥ* affineColumns k (active k) (Affine.genuine k).1)| := by
  unfold decision afterAffine
  rw [← translate_body,← translate_body,add_zero,spliced,spliced,select_blank,
    show gadgetBlock k *ᵥ message k s s = Q s from Worst.PublicRelation.Lifted.signal_product k s,
    genuine_body,select_actual]

/-! ## Adaptive measurements on the actual fresh self-key distribution -/

theorem affine_columns_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i,
        Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        (∀ y, DescribedAt i (afterAffine i d y) (bits i)) → actualGap i d ≤ ε i := by
  obtain ⟨ε,he,h⟩ := auxiliary_bound hl P
  obtain ⟨δ,hδ,h'⟩ := affine_messages hl P
  refine ⟨_,negligible_ofReal_add he hδ,?_⟩
  filter_upwards [h,h',HelperEntropy.space] with i hi hm hs
  intro d hd ht
  have hb : 2 * Fintype.card Unit ≤ NativeHints.budget i := by
    have ho : 1 ≤ remaining i := (show 0 < (i+1)^5 by positivity).trans_le hs
    simpa only [Fintype.card_unit,mul_one,pow_one,NativeHints.budget] using
      (Nat.pow_le_pow_right (show 0 < 2 by decide) ho)
  have hi' := hi (-(Affine.genuine i).1,0) (afterAffine i d) (combined_small i _ d hd) ht
  have hm' := hm Unit hb (fun _ ↦ ()) (fun _ ↦ affineColumns i (active i) (Affine.genuine i).1)
    (fun _ ↦ 0) (fun _ ↦ d) (fun _ ↦ hd)
  refine le_trans ?_ (add_le_add hi' hm')
  simp only [gap,after_actual,add_zero,← Finset.expect_add_distrib,actualGap]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

theorem adaptive_columns_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∀ y, DescribedAt i (afterAffine i (d i) y) (bits i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  obtain ⟨ε,he,hu⟩ := affine_columns_bound hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hu] with i hi hh
  exact ENNReal.ofReal_le_ofReal ((actual_le i _).trans (hh _ (hd i) hi))

theorem adaptive_groups (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∀ y, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (f : Fin (dimension i) → J), singletons i f + 5 * (bits i + reserve i) ≤ dimension i ∧
      Via i (groupMap i f) (afterAffine i (d i) y)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply adaptive_columns_secure hl P d hd
  filter_upwards [h] with i hi
  intro y
  obtain ⟨J,_,_,f,hf,hm⟩ := hi y
  exact groups_extra i f _ _ hm (profile_price i f _ hf)

theorem adaptive_pairs (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∀ y, ∃ π : Split i,
      Via i (groupMap i (partners i π)) (afterAffine i (d i) y)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply adaptive_groups hl P d hd
  filter_upwards [h,NativeHints.room 5] with i hi hr
  intro y
  obtain ⟨π,hπ⟩ := hi y
  refine ⟨_,inferInstance,inferInstance,partners i π,?_,hπ⟩
  have hs : singletons i (partners i π) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro l _
    simp [pair_bucket]
  rw [hs,dim_formula]
  unfold reserve bits at *
  omega

end FormalProof4FHE.LWE.GSWOneCircular.NativeAux
