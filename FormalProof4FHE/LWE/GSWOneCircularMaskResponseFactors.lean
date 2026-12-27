import FormalProof4FHE.LWE.GSWOneCircularResponseChoiceChoice

/-! # A signed factorization with separate exposed responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskResponse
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


open NativeHints (expose)
open CommonPhase (Signed Term)

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I]
local notation "cap" => I → Y → ℝ
local notation "tests" => I → Y → O
local notation "anchors" => I → Y → Y
local notation "piece" => I → SetK

/-- Each factor uses one block. Its mask test and coefficient bound are
unchanged by the upper signal on that block. The coefficient itself may
depend on all response bits. -/
def Factors (d r : ℕ) (B : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (H : I → SetK) (a w : I → Y → ℝ)
    (u : I → Y → Mask → ℝ),
    (∀ i, d ≤ (H i).card) ∧
    (∀ i y, ∃ (g : O) (x : Y), Mixture wire g r ∧ u i y = centered k g x) ∧
    (∀ i y s, u i (y + upperPart k (H i) s) = u i y ∧
      |w i (y + upperPart k (H i) s)| ≤ a i y) ∧
    (𝔼 y, ∑ i, a i y) ≤ B ∧
    ∀ y, centered k D y = ∑ i, w i y • u i y

theorem signed {d r : ℕ} {B : ℝ} (h : Factors k D d r B) :
    Signed k D d r 1 B := by
  obtain ⟨I,hI,H,a,w,u,hd,hg,hu,hb,hD⟩ := h
  refine ⟨I,hI,H,a,fun i _ y ↦ w i y • u i y,hd,?_,hb,fun _ ↦ hD⟩
  intro i y
  obtain ⟨g,x,hm,he⟩ := hg i y
  refine ⟨Unit,inferInstance,by simp,fun _ ↦ (),fun _ _ ↦ g,fun _ _ ↦ x,
    fun s ↦ w i (y+upperPart k (H i) s),fun _ _ ↦ hm,?_⟩
  exact fun s ↦ ⟨(hu i y s).2,by simp only [(hu i y s).1,he]⟩

theorem center_sum (y : Y) (c : ℝ) (w : I → ℝ) (g : I → O) (x : I → Y)
    (h : ∀ A, response k D A y = c + ∑ i, w i * response k (g i) A (x i)) :
    centered k D y = ∑ i, w i • centered k (g i) (x i) := by
  funext A
  simp only [centered,NativeFixedBody.uniform,h,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,Finset.expect_sum_comm,← Finset.mul_expect,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    add_sub_add_left_eq_sub]

theorem expanded {d r : ℕ} {B : ℝ} (H : piece) (a w : cap) (g : tests) (x : anchors)
    (hd : ∀ i, d ≤ (H i).card) (hg : ∀ i b, Mixture wire (g i b) r)
    (hw : ∀ i y, |w i y| ≤ a i (expose k (H i) y))
    (hb : (𝔼 y, ∑ i, a i (expose k (H i) y)) ≤ B)
    (he : ∀ y, ∃ c : ℝ, ∀ A, response k D A y = c +
      ∑ i, w i y * response k (g i (expose k (H i) y)) A (x i (expose k (H i) y))) :
    Factors k D d r B := by
  refine ⟨I,inferInstance,H,fun i y ↦ a i (expose k (H i) y),w,
    fun i y ↦ centered k (g i (expose k (H i) y)) (x i (expose k (H i) y)),hd,
    fun i y ↦ ⟨_,_,hg i _,rfl⟩,?_,hb,?_⟩
  · intro i y s
    have hr : expose k (H i) (y+upperPart k (H i) s) = expose k (H i) y := by
      rw [NativeHints.expose_add,NativeHints.cancel_upper,add_zero]
    exact ⟨by simp only [hr],by simpa only [hr] using hw i (y+upperPart k (H i) s)⟩
  intro y
  obtain ⟨c,hc⟩ := he y
  exact center_sum k D y c (fun i ↦ w i y) (fun i ↦ g i (expose k (H i) y))
    (fun i ↦ x i (expose k (H i) y)) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskResponse
