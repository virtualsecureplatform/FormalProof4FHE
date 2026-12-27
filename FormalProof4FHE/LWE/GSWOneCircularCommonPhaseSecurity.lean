import FormalProof4FHE.LWE.GSWOneCircularCommonPhaseTerms

/-! # From binary LWE to signed expansions at the common phase -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.CommonPhase
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "pen" => NativeHints.penalty k

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

theorem zero {d m : ℕ} (hd : d ≤ N) (hm : 1 ≤ m) (b : Y) :
    Local k d m D (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b := by
  refine ⟨Every,by simpa using hd,Unit,inferInstance,by simpa using hm,fun _ ↦ (),
    fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ b,?_⟩
  intro s
  simp

theorem finite (P : Polynomial ℕ) {d m : ℕ} {δ B : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ) (hd : d ≤ N) (hm : 1 ≤ m)
    (hD : OnMasks k D (P.eval k)) (h : Signed k D d (P.eval k) m B) :
    adv D ≤ pen + N * (B*δ) + N * δ := by
  refine (LabelledBlock.comparison k D Every).trans ?_
  exact add_le_add (add_le_add le_rfl (total_bound k D P hp hδ h))
    (NativeTag.mean k P hp hδ D hD _ _ (zero k D hd hm))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : ∀ᶠ i in atTop, OnMasks i (D i) (P.eval i))
    (hf : ∀ᶠ i in atTop, Signed i (D i) (d (atRoot i)) (P.eval i) (J.eval i) ↑(B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,h⟩ := NativeScale.pricing d hd hl (queryPoly (NativeFixedBody.budget P)) (J+1)
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*δ i)) := by
    simpa only [size_eq] using scaled size hδ
  have hb : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*(↑(B.eval i)*δ i))) := by
    simpa only [size_eq] using scaled size (scaled B hδ)
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small hb) he)
  filter_upwards [h,hD,hf,BlockChance.fits hd] with i hi hu hv hm
  have hJ : J.eval i ≤ (J+1).eval i := by simp
  apply ENNReal.ofReal_le_ofReal
  refine finite i _ P hi.2 hi.1 hm (by simp) hu ?_
  obtain ⟨I,hI,H,w,U,hh,ht,hw,hU⟩ := hv
  refine ⟨I,hI,H,w,U,hh,fun j b ↦ ?_,hw,hU⟩
  obtain ⟨L,hL,hc,hv⟩ := ht j b
  exact ⟨L,hL,hc.trans hJ,hv⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.CommonPhase
