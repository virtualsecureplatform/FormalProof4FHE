import FormalProof4FHE.LWE.GSWOneCircularMarkerReportsAdaptive

/-! # All but a linear number of actual control-mask markers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MarkerReports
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

open MaskCoins (correction reader read draw release restore pay)
open ShiftReports (vote)

/-! ## The original joint key under binary LWE -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "ListAt" i:arg l:arg => Fin l ↪ Fin (dimension i)

local notation "MarkersAt" i:arg l:arg => Fin l ↪ Fin (count i)
open SharedShift (Enough)

theorem comparison (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (h : ℕ → ℕ) (hh : Enough d h) (T H B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i)
    (hr : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l, ∃ p, ∃ J : MarkersAt i l,
      p ∉ Set.range L ∧ Weighted i L p J (h i) (H.eval i) (T.eval i) ↑(B.eval i : ℕ) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeProtocol.realGap i (D i))) := by
  obtain ⟨ε,hε,he⟩ := RowSwap.price d hd hl (queryPoly (queryPoly T)) H
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul
      (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible) B)
  filter_upwards [he,hh,hr] with i hi ht hx
  obtain ⟨l,L,p,J,hp,hx⟩ := hx
  have ha := ENNReal.ofReal_le_ofReal (bound i T hi.2 hi.1 L ht p hp J (D i) hx)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at ha
  exact ha

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (h : ℕ → ℕ) (hh : Enough d h) (P T B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l, ∃ p, ∃ J : MarkersAt i l,
      p ∉ Set.range L ∧ Reads i L p J (h i) (T.eval i) ↑(B.eval i : ℕ) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add (comparison d hd hl h hh (P+T+1) 1 B D ?_)
      (NativeFlip.zero_to_ideal (raise_dimension hd hl) P D hD))
  filter_upwards [hr] with i hi
  obtain ⟨l,L,p,J,hp,hx⟩ := hi
  refine ⟨l,L,p,J,hp,?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact budget i L p hp J _ (hD i) hx

end

/-! ## One actual marker per owner except the last -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "ListAt" i:arg l:arg => Fin l ↪ Fin (dimension i)

open SharedShift (Enough)

def owners (i : ℕ) : ListAt i (dimension i - 1) :=
  Fin.castLEEmb (Nat.sub_le _ _)

def exterior (i : ℕ) : Fin (dimension i) :=
  ⟨dimension i - 1,Nat.sub_lt (by rw [dim_formula]; positivity) (by decide)⟩

theorem outside (i : ℕ) : exterior i ∉ Set.range (owners i) := by
  rintro ⟨j,hj⟩
  exact (ne_of_lt j.isLt) (congrArg Fin.val hj)

theorem space : ∀ᶠ i in atTop, 55*i/2 ≤ dimension i - 1 := by
  filter_upwards [ControlSlots.available,eventually_ge_atTop 1] with i hi ht
  obtain ⟨f⟩ := hi
  have he := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at he
  omega

/-- Use one marker from each control except the last. The last mask row
provides the markers. Each reader may select the unread positions from
the complete release, including every public row. -/
theorem linear_family (hl : Hard twoWidths) (P T B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ d, Reads i (owners i) (exterior i)
      (MaskCoins.markers i (owners i) d) (55*i/2) (T.eval i) ↑(B.eval i : ℕ) (D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine ⟨(PrecisionGates.twoWidths_family hl).1,original twoWidths twoWidths_fits hl
    (fun i ↦ 55*i/2) ?_ P T B D hD ?_⟩
  · filter_upwards [RequestPairs.linear_bound] with i hi
    omega
  filter_upwards [hr] with i hi
  obtain ⟨d,hd⟩ := hi
  exact ⟨_,owners i,exterior i,MaskCoins.markers i (owners i) d,outside i,hd⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkerReports
