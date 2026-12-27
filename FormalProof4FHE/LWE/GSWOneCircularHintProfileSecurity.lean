import FormalProof4FHE.LWE.GSWOneCircularHintProfileBudget

/-! # Reading the affine part of the original fresh key before the quadratic part -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintProfile
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank difference)
open NativeHints (observeBody)
open RowShiftRank (phase)
open NativeAux (decision compressedView)

/-! ## A first observation on a genuine same-secret auxiliary batch -/

section

open NativeAux (afterAffine SmallBoth)
open NativeHints (actualGap actual_le)
open Affine.Digits (active)

theorem auxiliary (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (z : HelperEntropy.Observation i) (d : NativeAux.Observer i),
        SmallBoth i d (P.eval i) → Fits i d → NativeAux.gap i z d ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := NativeAux.transfer hl P
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add hε hε) DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [hh,Mini.Remix.smaller,space] with i hi hk hn
  intro z d hd ht
  have hA := hi hk (fun _ ↦ z) (fun s ↦ NativeAux.second i d s s)
    (fun s ↦ hd.2 s s)
  have hB := hi hk (fun _ ↦ z) (fun s ↦ NativeAux.second i d s (blank i))
    (fun s ↦ hd.2 s (blank i))
  refine le_trans ?_ (add_le_add (add_le_add hA hB) (simulated i hk (by omega) z d ht))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ NativeAux.four_terms _ _ _ _

end

/-! ## Applying the bound to the original same-key public and affine columns -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

open NativeAux (afterAffine SmallBoth)
open NativeHints (actualGap actual_le)
open Affine.Digits (active)

theorem absolute (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (ht : ∀ᶠ i in atTop, Fits i (afterAffine i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (actualGap i (D i))) := by
  obtain ⟨ε,hε,hh⟩ := auxiliary hl P
  obtain ⟨δ,hδ,ha⟩ := NativeHints.affine_messages hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε hδ)
  filter_upwards [hh,ha,ht,OppositePlant.room] with i hi hm hs hr
  have hu : Fintype.card Unit ≤ 2^OppositePlant.allowance i := by
    rw [Fintype.card_unit]
    exact Nat.one_le_two_pow
  have hx := hi (-(Affine.genuine i).1,0) (afterAffine i (D i))
    (NativeAux.combined_small i _ _ (hd i)) hs
  have hy := hm Unit (PairTranslation.fits i hr hu) (fun _ ↦ ())
    (fun _ ↦ NativeAux.affineColumns i (active i) (Affine.genuine i).1)
    (fun _ ↦ 0) (fun _ ↦ D i) (fun _ ↦ hd i)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add hx hy)
  simp only [NativeAux.gap,NativeAux.after_actual,add_zero,← Finset.expect_add_distrib,actualGap]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (ht : ∀ᶠ i in atTop, Fits i (afterAffine i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (actual_le i _)) (absolute hl P D hd ht)

theorem per_view (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (ht : ∀ᶠ i in atTop, ∀ y, RowShiftRank.rank i (afterAffine i (D i) y) ≤
      2^(dimension i-(2*NativeAux.bits i+2*i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hd
  filter_upwards [space,ht] with i hn hi
  exact of_branch i _ hn hi

theorem per_profile (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (ht : ∀ᶠ i in atTop, ∀ y s, rankAt i (afterAffine i (D i) y) s ≤
      2^(dimension i-(NativeAux.bits i+2*i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hd
  filter_upwards [space,ht] with i hn hi
  exact of_pointwise i _ (by omega) hi

theorem full_rate (b : ℕ) :
    ∀ᶠ i in atTop, b*(2*NativeAux.bits i+2*i) ≤ dimension i := by
  filter_upwards [HelperEntropy.projection_space (2*b)] with i hi
  rw [dim_formula i]
  unfold NativeAux.bits
  have hx : 2*(width (atRoot i)*dimension (atRoot i))+2*i ≤
      2*(width (atRoot i)*dimension (atRoot i)+(2*i+1)) := by omega
  refine (Nat.mul_le_mul_left b hx).trans ?_
  rw [← mul_assoc,mul_comm b]
  exact hi.trans (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintProfile
