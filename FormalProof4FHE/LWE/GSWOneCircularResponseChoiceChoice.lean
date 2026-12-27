import FormalProof4FHE.LWE.GSWOneCircularResponseChoiceRegion

/-! # Choosing a response block without a gate bound on the choice -/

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
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

local notation "variant" T:arg b:arg s:arg => b + upperPart k T s
variable {I : Type} [Fintype I]
  (H : I → Finset (Fin (dimension k)))
  (R : I → Correction.Affine.Body k → Prop)

theorem overlap_le : overlap k H R ≤ Fintype.card I := by
  apply Finset.expect_le Finset.univ_nonempty
  intro b _
  have h (i : I) (_ : i ∈ Finset.univ) : cost k H R i b ≤ 1 := by
    unfold cost
    split <;> norm_num
  simpa using Finset.sum_le_sum h

def Chosen (m : ℕ) (c : Y → I) := Region k D H (fun i b ↦ c b = i) m

def Stable (c : Y → I) :=
  ∀ i b s, c (variant (H i) b s) = i → c b = i

theorem stable (c : Y → I) (h : Stable k H c) :
    overlap k H (fun i b ↦ c b = i) ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro b _
  have he (i : I) (_ : i ∈ Finset.univ) :
      cost k H (fun j y ↦ c y = j) i b ≤ if c b = i then 1 else 0 := by
    unfold cost
    split
    · next hi =>
        obtain ⟨s,hs⟩ := hi
        rw [ite_eq_left (h i b s hs)]
    split <;> norm_num
  simpa using Finset.sum_le_sum he

theorem selected {d m : ℕ} {B : ℝ} (hd : ∀ i, d ≤ (H i).card) (c : Y → I)
    (h : Chosen k D H m c) (hc : overlap k H (fun i y ↦ c y = i) ≤ B) :
    ResponseCover.Covered k D d m B 0 := by
  apply covered k D H _ hd h hc
  have hz (y : Y) : miss k (fun i b ↦ c b = i) y = 0 :=
    ite_eq_left ⟨c y,rfl⟩
  simp [hz]

def Select (d m l : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (H : I → SetK) (c : Y → I),
    (∀ i, d ≤ (H i).card) ∧ (Fintype.card I ≤ l ∨ Stable k H c) ∧ Chosen k D H m c

theorem select {d m l : ℕ} (h : Select k D d m l) :
    ResponseCover.Covered k D d m (↑l + 1) 0 := by
  obtain ⟨I,hI,H,c,hd,hc,he⟩ := h
  apply selected k D H hd c he
  rcases hc with h|h
  · exact (overlap_le k H _).trans (le_trans (Nat.cast_le.mpr h) (le_add_of_nonneg_right zero_le_one))
  exact (stable k H c h).trans (le_add_of_nonneg_left (by positivity))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Chooses (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ J L : Polynomial ℕ, ∀ᶠ i in atTop,
    Select i (D i) (d (atRoot i)) (J.eval i) (L.eval i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : ∀ᶠ i in atTop, OnMasks i (D i) (P.eval i)) (h : Chooses d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨J,L,ha⟩ := h
  have hn : negligible (fun _ : ℕ ↦ ENNReal.ofReal 0) := by
    simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  refine ResponseCover.security d hd hl P J (L+1) D hD hn ?_
  filter_upwards [ha] with i hi
  simpa using select i (D i) hi

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Chooses twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,fun P D hD ↦ security twoWidths twoWidths_fits hl P D
    (Eventually.of_forall fun i ↦ NativeTag.onMasks i _ (hD i))⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseChoice
