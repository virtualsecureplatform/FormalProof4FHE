import FormalProof4FHE.LWE.GSWOneCircularExactSampleComparison

/-! # Preserving table privacy with one noiseless position -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactSample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table signals)

open IntervalCover.Circuit.Gates.Decode (budget)
open TableParity (Tags)

open FixedBlock (clear)

open FixedBlock (allowance Blocks)

/-! ## Preserving table privacy with one noiseless ordinary position -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "regular" => OuterLWE.Secure index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "clean" i:arg Z:arg U:arg c:arg => CleanSample.fresh c (narrow (index i)) (Z i) (U i) (pure 0)
local notation "cutoff" i:arg => CleanSample.bits i + 1

def Safe (Z : Tags) (U : Blocks) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ c : Cols i, (∀ s, Z i (clear (U i) s) c = 0) →
      ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        FixedBlock.distance (clean i Z U c) F ≤ δ i

theorem safe {Z : Tags} (hp : TableParity.Private Z) (U : Blocks)
    (Q : Polynomial ℕ) (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ Q.eval i) : Safe Z U := by
  have ht : ∀ᶠ i in atTop, 2^(cutoff i) ≤ (4*CleanSample.bound).eval i := by
    refine Eventually.of_forall fun i ↦ ?_
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
    exact CleanSample.small i
  intro P
  obtain ⟨δ,hd,hn⟩ := ResponsePad.uniform_bound hp P
  obtain ⟨γ,hg,hv⟩ := LowInnerProduct.visible hp U _ Q _ hu ht (FirstMask.budget P)
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add (scaled CleanSample.bound (scaled Q (negligible_ofReal_add hd hd))) hg)
    (scaled Q hd),?_⟩
  filter_upwards [hu,hv,CleanSample.enough] with i hi hs hr
  have hn₀ := (hn i).1
  have hg₀ := hs.1
  have hq : (2:ℝ)^(U i).card ≤ (↑(Q.eval i:ℕ):ℝ) := by exact_mod_cast hi
  have hc : ((2*narrowPrecision (index i)+1:ℕ):ℝ) ≤ (↑(CleanSample.bound.eval i:ℕ):ℝ) :=
    by exact_mod_cast CleanSample.count_bound i
  refine ⟨by positivity,fun c hz F hf ↦ ?_⟩
  refine (bound _ _ _ _ hr.1 (CleanSample.covers i) (narrow_support_bound _)
    hz (TableParity.near_le _ _ (by have := ResponsePad.cost P i (U i); omega) (hn i).2)
      F hf).trans ?_
  exact add_le_add (add_le_add (mul_le_mul hc
      (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity) (Nat.cast_nonneg _))
    (hs.2 _ (fun a z ↦ budget (fit c hf a z) (CleanSample.budget_bound i P))))
    (mul_le_mul_of_nonneg_right hq hn₀)

theorem ordinary (hl : regular) (U : Blocks) (Q : Polynomial ℕ)
    (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ Q.eval i) : Safe 0 U :=
  safe (TableParity.ordinary hl) U Q hu

theorem binary (hl : regular) : Safe 0 (fun _ ↦ ∅) :=
  ordinary hl _ 1 (Eventually.of_forall fun i ↦ by simp)

end

/-! ## An exact challenge versus a full independent uniform response -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "regular" => OuterLWE.Secure index aux
local notation "clean" i:arg Z:arg U:arg c:arg => CleanSample.fresh c (narrow (index i)) (Z i) (U i) (pure 0)
local notation "prodTags" => IntervalOrdinary.correction
local notation "logarithmic" => FixedBlock.logBlock

theorem back (U : Blocks) (hu : OrdinaryChallenge.Covers U) (hs : Safe prodTags U) :
    IntervalTriangle.Private := by
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := hs (FirstMask.budget (allowance P))
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hu,ht,FreeSet.ready] with i hi hv hr
  obtain ⟨c,hc⟩ := ResponsePad.first i hr.2.1
  have hz := fun s ↦ FixedBlock.clean i (U i) s c (hi c hc)
  obtain ⟨G,hg,he,_⟩ := FixedBlock.forward (χ i) (prodTags i) (U i)
    (fun j ↦ FirstMask.translation j (width (index i)-width (index i)/3)) (F i)
  have ht₀ := budget (hg _ (hf i)) (FixedBlock.available i (U i) P)
  apply ENNReal.ofReal_le_ofReal
  change TableParity.dist (χ i) (prodTags i) (F i) ≤ δ i
  rw [← he,inject _ _ _ c hz]
  exact hv.2 c hz _ (budget (CleanSample.jitter_fit c _ ht₀)
    (CleanSample.budget_bound i (allowance P)))

theorem joint_iff : IntervalTriangle.Private ↔ Safe prodTags logarithmic :=
  ⟨fun hp ↦ safe hp _ _ LowInnerProduct.logarithmic,back _ ResponsePad.ordinary_first⟩

theorem to_game (U : Blocks) (hu : OrdinaryChallenge.Covers U) (hs : Safe prodTags U) :
    CleanSample.Game U 1 := by
  intro P
  obtain ⟨δ,hd,ht⟩ := hs (FirstMask.budget P)
  refine ⟨_,negligible_ofReal_add hd hd,?_⟩
  filter_upwards [hu,ht] with i hi hv
  refine ⟨add_nonneg hv.1 hv.1,fun c hc F hf ↦ ?_⟩
  have he := hv.2 c (fun s ↦ FixedBlock.clean i (U i) s c (hi c hc))
  have hb := CleanSample.budget_bound i P
  exact (pad c _ F).trans (add_le_add (he _ (budget hf (by omega)))
    (he _ (budget (ResponsePad.blind_cost 1 c hf) hb)))

theorem challenge_iff (hl : regular) : IntervalTriangle.Private ↔ CleanSample.Game logarithmic 1 :=
  ⟨fun hp ↦ to_game _ ResponsePad.ordinary_first (joint_iff.mp hp),fun hs ↦
    ResponsePad.sufficient hl (Eventually.of_forall fun _ ↦ one_dvd _)
      (CleanSample.to_noisy _ ResponsePad.ordinary_first _ hs)⟩

theorem sparse (hl : regular) (hs : CleanSample.Game FixedBlock.front 1) : Full :=
  CleanSample.full hl FixedBlock.delayed_first (Eventually.of_forall fun _ ↦ one_dvd _) hs

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactSample
