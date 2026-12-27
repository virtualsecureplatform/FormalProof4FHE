import FormalProof4FHE.LWE.GSWOneCircularResponseCoverSecurity

/-! # A list of tests on each region of the response space -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseChoice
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

open NativeHints (expose)
open ResponseCover (amount deficit ListAt)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

local notation "variant" T:arg b:arg s:arg => b + upperPart k T s
variable {I : Type} [Fintype I]
  (H : I → Finset (Fin (dimension k)))
  (R : I → Correction.Affine.Body k → Prop)

/-- When y is assigned to i, the mask test can use a summary of y
together with all data left after exposing relative words in H i. -/
def Region (m : ℕ) :=
  ∀ i, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ a : Y → L, ∀ x y, R i x → R i y → expose k (H i) x = expose k (H i) y → a x = a y →
      centered k D x = centered k D y

def eligible (i : I) (b : Y) (s : Ks) := R i (variant (H i) b s)

noncomputable def cost (i : I) (b : Y) : ℝ := if ∃ s, eligible k H R i b s then 1 else 0

noncomputable def overlap := 𝔼 b, ∑ i, cost k H R i b

noncomputable def miss (b : Y) : ℝ := if ∃ i, R i b then 0 else 1

omit [Fintype I] in
theorem lists {m : ℕ} (h : Region k D H R m) (i : I) (b : Y) :
    ListAt k (H i) D m b (eligible k H R i b) := by
  obtain ⟨L,hL,hm,a,ha⟩ := h i
  refine ⟨L,hL,hm,fun s ↦ a (variant (H i) b s),?_⟩
  intro s t hs ht _ he
  exact ha _ _ hs ht (by simp only [NativeHints.expose_add,NativeHints.cancel_upper]) he

omit [Fintype I] in
theorem paid (s : Ks) (y : Y) (i : I) :
    amount k H (cost k H R) (eligible k H R) s y i = if R i y then 1 else 0 := by
  let b := y - upperPart k (H i) s
  have he : eligible k H R i b s ↔ R i y := by simp [eligible,b]
  by_cases h : R i y
  · have hh : ∃ t, eligible k H R i b t := ⟨s,he.mpr h⟩
    change (if eligible k H R i b s then cost k H R i b else 0) = _
    rw [ite_eq_left (he.mpr h),cost,ite_eq_left hh,ite_eq_left h]
  change (if eligible k H R i b s then cost k H R i b else 0) = _
  rw [ite_eq_right (mt he.mp h),ite_eq_right h]

theorem unassigned (s : Ks) (y : Y) :
    deficit k H (cost k H R) (eligible k H R) s y = miss k R y := by
  simp only [deficit,paid,miss]
  split
  · next h =>
      obtain ⟨i,hi⟩ := h
      refine max_eq_right (sub_nonpos.mpr ?_)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ i))
      · rw [ite_eq_left hi]
      split <;> norm_num
  next h =>
    push Not at h
    simp [h]

theorem covered {d m : ℕ} {B η : ℝ} (hd : ∀ i, d ≤ (H i).card)
    (h : Region k D H R m) (hc : overlap k H R ≤ B) (he : (𝔼 y, miss k R y) ≤ η) :
    ResponseCover.Covered k D d m B η := by
  refine ⟨I,inferInstance,H,cost k H R,eligible k H R,hd,?_,hc,?_,lists k D H R h⟩
  · intro i b
    unfold cost
    split <;> norm_num
  simpa only [unassigned,Finset.expect_const Finset.univ_nonempty] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseChoice
