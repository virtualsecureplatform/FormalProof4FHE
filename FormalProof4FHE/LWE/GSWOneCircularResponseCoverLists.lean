import FormalProof4FHE.LWE.GSWOneCircularCommonPhaseSecurity

/-! # A fractional cover using lists of centered mask tests -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseCover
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

open CommonPhase (Signed Term)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

local notation "Label" T:arg => NativeHints.Label k T

local notation "variant" T:arg b:arg s:arg => b + upperPart k T s
variable {I : Type} [Fintype I]
  (H : I → Finset (Fin (dimension k))) (Wgt : I → Correction.Affine.Body k → ℝ)
  (A : I → Correction.Affine.Body k → Bits (dimension k) → Prop)

def ListAt (m : ℕ) (b : Y) (U : Ks → Prop) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ a : Ks → L, ∀ s t, U s → U t → record k T s = record k T t → a s = a t →
      centered k D (variant T b s) = centered k D (variant T b t)

theorem representatives {m : ℕ} {b : Y} {U : Ks → Prop} (h : ListAt k T D m b U) :
    ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
      ∃ (a : Ks → L) (x : Label T → L → Y), ∀ s, U s →
        centered k D (variant T b s) = centered k D (x (record k T s) (a s)) := by
  obtain ⟨L,hL,hm,a,ha⟩ := h
  let key (l : Label T) (j : L) (t : Ks) := U t ∧ record k T t = l ∧ a t = j
  let rep (l : Label T) (j : L) := if h : ∃ t, key l j t then h.choose else (fun _ ↦ false)
  refine ⟨L,hL,hm,a,fun l j ↦ variant T b (rep l j),?_⟩
  intro s hs
  have hex : ∃ t, key (record k T s) (a s) t := ⟨s,hs,rfl,rfl⟩
  have hr : key (record k T s) (a s) (rep (record k T s) (a s)) := by
    unfold rep
    rw [dite_eq_left hex]
    exact hex.choose_spec
  exact ha s _ hs hr.1 hr.2.1.symm hr.2.2.symm

theorem term {r m : ℕ} {B : ℝ} {b : Y} {U : Ks → Prop} (hD : OnMasks k D r)
    (h : ListAt k T D m b U) (w : Ks → ℝ) (hw : ∀ s, |w s| ≤ B) (hz : ∀ s, w s ≠ 0 → U s) :
    Term k T r m B (fun s ↦ w s • centered k D (variant T b s)) := by
  obtain ⟨L,hL,hm,a,x,hx⟩ := representatives k T D h
  choose g y hg he using hD
  refine ⟨L,hL,hm,a,fun l j ↦ g (x l j),fun l j ↦ y (x l j),w,fun _ _ ↦ hg _,?_⟩
  intro s
  refine ⟨hw s,?_⟩
  by_cases h : w s = 0
  · simp [h]
  exact congrArg (fun u : Mask → ℝ ↦ w s • u) ((hx s (hz s h)).trans (he _))

noncomputable def amount (s : Ks) (y : Y) (i : I) :=
  let b := y - upperPart k (H i) s
  if A i b s then Wgt i b else 0

def Covers := (∀ i b, 0 ≤ Wgt i b) ∧ ∀ s y, 1 ≤ ∑ i, amount k H Wgt A s y i

noncomputable def share (s : Ks) (y : Y) (i : I) :=
  amount k H Wgt A s y i / max 1 (∑ j, amount k H Wgt A s y j)

theorem sum (h : Covers k H Wgt A) (s : Ks) (y : Y) : (∑ i, share k H Wgt A s y i) = 1 := by
  simp only [share,← Finset.sum_div]
  rw [max_eq_right (h.2 s y)]
  exact div_self (zero_lt_one.trans_le (h.2 s y)).ne'

noncomputable def deficit (s : Ks) (y : Y) :=
  max (1 - ∑ i, amount k H Wgt A s y i) 0

theorem balance (s : Ks) (y : Y) :
    1 - ∑ i, share k H Wgt A s y i = deficit k H Wgt A s y := by
  simp only [deficit,share,← Finset.sum_div]
  by_cases h : 1 ≤ ∑ i, amount k H Wgt A s y i
  · rw [max_eq_right h,div_self (zero_lt_one.trans_le h).ne',sub_self,max_eq_right (sub_nonpos.mpr h)]
  rw [max_eq_left (le_of_not_ge h),div_one,max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

omit [Fintype I] in
theorem amount_eq (s : Ks) (b : Y) (i : I) :
    amount k H Wgt A s (variant (H i) b s) i = if A i b s then Wgt i b else 0 := by
  simp only [amount,add_sub_cancel_right]

theorem bound (h : ∀ i b, 0 ≤ Wgt i b) (s : Ks) (b : Y) (i : I) :
    |share k H Wgt A s (variant (H i) b s) i| ≤ Wgt i b := by
  have hp := le_max_left (1:ℝ) (∑ j, amount k H Wgt A s (variant (H i) b s) j)
  have hw := h i b
  rw [share,amount_eq]
  split
  · rw [abs_of_nonneg (div_nonneg hw (zero_le_one.trans hp))]
    exact div_le_self hw hp
  rw [zero_div,abs_zero]
  exact hw

theorem active (s : Ks) (b : Y) (i : I) (h : share k H Wgt A s (variant (H i) b s) i ≠ 0) :
    A i b s := by
  by_contra hn
  rw [share,amount_eq,ite_eq_right hn,zero_div] at h
  exact h rfl

theorem signed {r d m : ℕ} {B : ℝ} (hD : OnMasks k D r) (hd : ∀ i, d ≤ (H i).card)
    (h : Covers k H Wgt A) (hb : (𝔼 b, ∑ i, Wgt i b) ≤ B)
    (ha : ∀ i b, ListAt k (H i) D m b (A i b)) : Signed k D d r m B := by
  refine ⟨I,inferInstance,H,Wgt,
    fun i s y ↦ share k H Wgt A s y i • centered k D y,hd,?_,hb,?_⟩
  · intro i b
    exact term k (H i) D hD (ha i b) _
      (fun s ↦ bound k H Wgt A h.1 s b i) (fun s ↦ active k H Wgt A s b i)
  intro s y
  rw [← Finset.sum_smul,sum k H Wgt A h,one_smul]

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseCover
