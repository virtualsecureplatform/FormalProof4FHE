import FormalProof4FHE.LWE.GSWOneCircularTableShiftAction

/-! # A bound for affine tables selected by a label -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.TableShift

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (down low low_apply move)
open NativeShift (shifted shifted_gates)
open BareTriangle (sample output project projected observer)

/-! ## Testing affine translations of the small table through the original observer -/

section

open NativeTriangle (DimFamily)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "a" => cutoff k
local notation "l" => padding k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "b" => width (atRoot k) - 2*scale k
local notation "v" => 2^(scale k + atRoot k)
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "fix" => observe k
local notation "wire" => StoredParity.Circuit.wires k
local notation "obs" => HelperEntropy.Observation k
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "eta" => NativeTriangle.cost m k
local notation "rand" => SparseFlip.randomize k

local notation "Mid" => BatchTranscript (ZMod (modulus k)) (m.len k) (count k)
local notation "highPart" => NativeTriangle.correction E g pub a l
local notation "field" => ZMod (modulus (atRoot k))
local notation "vector" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))

def extend (Z : Mid) : obs := (Restriction.masks E (Z.1,0),Z.2)

theorem project_add (Y : obs) (Z : Mid) :
    project E (Y + extend m k Z) = project E Y + Z := by
  have he : project E (extend m k Z) = Z := BareTriangle.left E Z.1 0 Z.2
  exact (show project E (Y + extend m k Z) = project E Y + project E (extend m k Z)
    from rfl).trans (congrArg (project E Y + ·) he)

def jury (D : offer) (Z : Tr) : offer :=
  shifted k (BareTriangle.test m k D) (extend m k (highPart Z))

theorem jury_score (D : offer) (Z : Tr) (x : Keys) :
    score (output E g pub rad retry x false) (move (reduce (rand D)) (highPart Z)) =
      fix (jury m k D Z) (pad x) (blank k) := by
  rw [BareTriangle.false_law,observe_blank]
  have he : liftObserver g N pub (jury m k D Z) =
      fun y ↦ move (reduce (rand D)) (highPart Z) (project E y) := by
    funext y
    simp only [liftObserver,jury,NativeShift.shifted,unpack,readView_storeTranscript,
      BareTriangle.test,BareTriangle.saved,project_add,move]
  rw [he]
  rfl

theorem fair_jury (D : offer) (Z : Tr) : score fair (jury m k D Z) = score fair D := by
  rw [jury,NativeShift.shift_ideal,BareTriangle.ideal_score]

noncomputable def budget (P : Polynomial ℕ) := queryPoly (BareTriangle.budget P)

theorem gates (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) (Z : Tr) :
    Mixture wire (jury m k D Z) ((budget P).eval k) :=
  NativeShift.shifted_gates k _ _ (BareTriangle.gates m k P _ hD) _

noncomputable def deviation (D : offer) (x : Keys) (z : vector) :=
  |score (ordinary (narrow idx) x z) (observer m k D) - score fair D|

def Upper (Z : Tr) : Prop := down v Z = 0

theorem scaled (Z : Tr) (hk : ok) : Upper m k ((2:field)^b • Z) :=
  multiple (NativeTriangle.split_low k hk) b
    (pow_dvd_pow 2 (NativeTriangle.bits_fit k hk).1) Z

theorem estimate (hk : ok) (he : B ≤ 2^idx) (D : offer) (x : Keys) (Z : Tr)
    (hz : Upper m k Z) :
    deviation m k D x (phase x Z) ≤ eta + SparseBlank.error k (jury m k D Z) (pad x) := by
  have ht := cost E g pub a (NativeTriangle.split_low k hk) (NativeTriangle.split_large k hk)
    (modulus_split k hk) (NativeTriangle.scale_power k hk)
    (pow_dvd_pow 2 (NativeTriangle.bits_fit k hk).1) rfl rad retry B
    (NativeTriangle.scales k hk he) (narrow idx) (narrow_support_bound idx)
    (reduce (rand D)) x Z hz
  rw [jury_score] at ht
  refine (abs_sub_le _ _ _).trans (add_le_add (ht.trans ?_) ?_)
  · unfold NativeTriangle.cost
    exact le_add_of_nonneg_right (by unfold Recycle.cost; positivity)
  rw [← fair_jury m k D Z]
  exact le_rfl

end

/-! ## Secret-dependent selection of a whole affine table -/

section

open NativeTriangle (DimFamily)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "B" => narrowPrecision (atRoot k)
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "eta" => NativeTriangle.cost m k

open HiddenPositions (Enough risk)
open SparseFlip (indicator)

variable {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
variable {j : ℕ} {ε : ℝ}

noncomputable def price (ε : ℝ) := eta + SparseBlank.price k (twoWidths idx) ε

theorem finite (hk : ok) (he : B ≤ 2^idx) (P : Polynomial ℕ)
    (h : JointCompression.Close k (twoWidths idx) ((SparseFlip.budget (budget P)).eval k) ε)
    (X : S → Keys) (U : S → Finset (Fin N))
    (hx : ∀ x, pad (X x) = indicator (U x))
    (hc : ∀ x, (U x).card ≤ j) (hi : Function.Injective U)
    (hs : Enough k (twoWidths idx) j (Fintype.card S) (Fintype.card J))
    (label : S → J) (D : J → offer) (Z : J → Tr)
    (hD : ∀ r, Mixture wire (D r) (P.eval k)) (hz : ∀ r, Upper m k (Z r)) :
    (𝔼 x, deviation m k (D (label x)) (X x) (phase (X x) (Z (label x)))) ≤ price m k ε := by
  have ht := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    estimate m k hk he (D (label x)) (X x) (Z (label x)) (hz _)
  simp only [hx,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht.trans (add_le_add le_rfl (SparseBlank.sparse k (budget P) h U hc hi label hs
    (fun r ↦ jury m k (D r) (Z r)) (fun r ↦ gates m k P _ (hD r) _)))

def Valid (S : Type) [Fintype S] (c : ℕ) (X : S → Keys) :=
  ∃ (j : ℕ) (U : S → Finset (Fin N)), (∀ x, pad (X x) = indicator (U x)) ∧
    (∀ x, (U x).card ≤ j) ∧ Function.Injective U ∧
    Enough k (twoWidths idx) j (Fintype.card S) c

def Private (gates : ℕ) (δ : ℝ) : Prop :=
  ∀ (S J : Type) [Fintype S] [Nonempty S] [Fintype J] (X : S → Keys)
    (label : S → J) (D : J → offer) (Z : J → Tr),
    Valid m k S (Fintype.card J) X →
    (∀ r, Mixture wire (D r) gates) → (∀ r, Upper m k (Z r)) →
      (𝔼 x, deviation m k (D (label x)) (X x) (phase (X x) (Z (label x)))) ≤ δ

theorem security (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Private m i (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl (SparseFlip.budget (budget P))
  refine ⟨_,negligible_ofReal_add (NativeTriangle.cost_small m) (SparseBlank.price_small he),?_⟩
  filter_upwards [h,smaller,NativeTriangle.narrow_eventually] with i hi hk hn
  intro S J _ _ _ X label D Z hX hD hz
  obtain ⟨j,U,hx,hc,hU,hs⟩ := hX
  exact finite m i hk hn P hi X U hx hc hU hs label D Z hD hz

end

end FormalProof4FHE.LWE.GSWOneCircular.TableShift
