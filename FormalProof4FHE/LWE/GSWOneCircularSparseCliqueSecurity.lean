import FormalProof4FHE.LWE.GSWOneCircularSparseCliqueSignal

/-! # Fresh GSW with a random signed shift on a sparse set of pairs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseClique
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open FreshSphere (order bits flip flip_eq spare)
open FreshSphere renaming radius → halfSize
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Products LinearPart product gadgetBlock signal_product at_level at_public)

/-! ## A uniform bound over all signs and additional fixed shifts -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k

local notation "Rows" => Finset (Fin (dimension k))

local notation "Cp" => center (modulus k)
local notation "Bags" => supports (dimension k)
local notation "Opts" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "fix" => observe k
local notation "offset" => observeBody k

def candidates (h : ℕ) (s : Ks) (a : Rows → Ks) : Finset (Code N h) :=
  (Bags (2*h)).image fun U ↦ encode h s (a U) U

theorem number (h : ℕ) (s : Ks) (a : Rows → Ks) :
    (candidates k h s a).card = (dimension k).choose (2*h) := by
  rw [candidates,Finset.card_image_of_injective _ (injective h s a),size]

noncomputable def changeGap (h : ℕ) (D : offer) (z : Y) (a : Opts) :=
  𝔼 s, 𝔼 U ∈ Bags (2*h), |offset D s (sig s - shift k (a s U) U + z) -
    fix D s (blank k)|

theorem as_list (h : ℕ) (D : offer) (z : Y) (a : Opts) :
    changeGap k h D z a = 𝔼 s, 𝔼 c ∈ candidates k h s (a s),
      |score (testLaw s (translate k (Cp c) z)) D -
        score (testLaw s (stamp (native k) pub (blank k))) D| := by
  apply Finset.expect_congr rfl
  intro s _
  rw [candidates,Finset.expect_image (injective h s (a s)).injOn]
  apply Finset.expect_congr rfl
  intro U hu
  rw [identity k h s _ U (Finset.mem_powersetCard.mp hu).2,as_message]

end

theorem bound (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (h : ℕ) D,
        2*h ≤ dimension i →
        (few (dimension i) h).card * 2^reserve i (dims (atRoot i)) ≤
          (dimension i).choose (2*h) →
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ z a, changeGap i h D z a ≤ ε i := by
  obtain ⟨ε,he,h⟩ := FreshLabels.lists dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro m D hm hr hD z a
  rw [as_list]
  refine hi (Code (dimension i) m) (fun s ↦ candidates i m s (a s))
    _ (fun _ ↦ D) (fun c ↦ translate i (center (modulus i) c) z)
    (fun _ ↦ stamp (native i) (publicSamples i) (blank i)) (Nat.choose_pos hm)
    (fun s ↦ (number i m s (a s)).ge) ?_ (fun _ ↦ hD)
  rw [code_card,mul_assoc]
  exact Nat.mul_le_mul_left _ hr

theorem uniform (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D,
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ z a, changeGap i (halfSize i) D z a ≤ ε i := by
  obtain ⟨ε,he,h⟩ := bound twoWidths twoWidths_fits hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h,enough] with i hi hh
  exact fun D hD ↦ hi _ D hh.1 hh.2 hD

/-! ## Random shifts that leave the masks, public key and all other responses intact -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k

local notation "adv" => advantage (native k) N pub (fresh k)

local notation "Rows" => Finset (Fin (dimension k))

local notation "Bags" => supports (dimension k)
local notation "fix" => observe k
local notation "offset" => observeBody k
local notation "h₀" => FreshSphere.radius k

noncomputable def profile (D : offer) (w : Y) : ℝ :=
  𝔼 s, (offset D s (sig s + w) - fix D s (blank k))

theorem anchor (D : offer) : |profile k D 0| = adv D := by
  rw [NativeHints.advantage_eq,profile]
  simp only [NativeHints.genuine_body,add_zero]

noncomputable def leaf (D : offer) (z : Y) (U : Rows) (a : Ks) : ℝ :=
  profile k D (z - shift k a U)

theorem branches (h : ℕ) (D : offer) (z : Y) (a : Rows → Ks) :
    (𝔼 U ∈ Bags (2*h), |leaf k D z U (a U)|) ≤ changeGap k h D z (fun _ ↦ a) := by
  rw [changeGap,Finset.expect_comm]
  refine Finset.expect_le_expect fun U _ ↦ ?_
  rw [leaf,profile]
  simp only [← add_sub_assoc,add_sub_right_comm]
  exact Finset.abs_expect_le _ _

noncomputable def movement (D : offer) (a : Rows → Ks) :=
  |profile k D 0 - 𝔼 U ∈ Bags (2*h₀), leaf k D 0 U (a U)|

theorem close (D : offer) (a : Rows → Ks) :
    |adv D - movement k D a| ≤ changeGap k h₀ D 0 (fun _ ↦ a) := by
  rw [← anchor,movement]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  exact (Finset.abs_expect_le _ _).trans (branches k h₀ D 0 a)

end

theorem profile_bound (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D,
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ (z : Affine.Body i) (a : Finset (Fin (dimension i)) → Bits (dimension i)),
        (𝔼 U ∈ supports (dimension i) (2*halfSize i), |leaf i D z U (a U)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := uniform hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro D hD z a
  exact (branches i _ D z a).trans (hi D hD _ _)

theorem circular_iff (hl : Hard twoWidths)
    (a : ∀ i, Finset (Fin (dimension i)) → Bits (dimension i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (D i) (a i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh⟩ := uniform hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) he)
    filter_upwards [hh] with i hi
    apply ENNReal.ofReal_le_ofReal
    have hu := (close i (D i) (a i)).trans (hi _ (hD i) _ _)
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

end FormalProof4FHE.LWE.GSWOneCircular.SparseClique
