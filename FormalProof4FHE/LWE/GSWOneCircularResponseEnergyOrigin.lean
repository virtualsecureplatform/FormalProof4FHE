import FormalProof4FHE.LWE.GSWOneCircularResponseEnergyVariance
import FormalProof4FHE.LWE.GSWOneCircularNativeFlipReference

/-! # The original distinguishing advantage and shift zero -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseEnergy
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

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferenceLaw (response freshPair)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "freshView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem source (d : offer) : score freshView d = 𝔼 A, average k d A 0 := by
  rw [ZeroResponse.source_eq]
  unfold average
  conv_rhs => rw [Finset.expect_comm]
  simp only [score,SimultaneousKeys.actual,fixedRealView,GSWBinaryRandomization.realView,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,point,rate,signal,
    add_zero]
  rfl

theorem ideal (d : offer) : score uniformView d = 𝔼 A, baseline k d A := by
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,baseline,rate]
  rw [← Finset.univ_product_univ,Finset.expect_product]

noncomputable def origin (d : offer) := |𝔼 A, bias k d A 0|

theorem origin_eq (d : offer) : origin k d = |score freshView d - score uniformView d| := by
  simp only [origin,bias,Finset.expect_sub_distrib,source,ideal]

theorem original_iff (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) ↔
      negligible (fun i ↦ ENNReal.ofReal (origin i (d i))) := by
  have hz := NativeFlip.zero_to_ideal hl P d hd
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hz)
    intro i
    rw [origin_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h hz)
  intro i
  rw [origin_eq,abs_sub_comm (score (GSWOneCircular.zero _ _ _ _) _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseEnergy
