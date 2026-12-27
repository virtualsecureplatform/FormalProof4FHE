import FormalProof4FHE.LWE.GSWOneCircularBareTriangleExterior

/-! # A signed comparison of two smaller tables under the same hidden secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BareTriangle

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

/-! ## The induced test and both of its conditional scores -/

section

open NativeTriangle (DimFamily)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "a" => cutoff k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "b" => width (atRoot k) - 2*scale k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "fix" => observe k
local notation "wire" => StoredParity.Circuit.wires k
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "eta" => NativeTriangle.cost m k
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "realTest" => NativeTriangle.observer m k
local notation "rand" => SparseFlip.randomize k

open NativeTriangle (split_low split_large scale_power bits_fit scales)
open SparseFlip (real_bound fair_rotation)

def view (x : Keys) (flag : Bool) : ProbComp Tr :=
  sample b (narrow idx) x flag

def observer (D : offer) := realTest (rand D)

noncomputable def rate (D : offer) (x : Keys) (flag : Bool) :=
  score (view m k x flag) (observer m k D)

noncomputable def realMean (D : offer) := 𝔼 s, fix D s s

theorem cost (hk : ok) (he : B ≤ 2^idx) (D : offer) (x : Keys) (flag : Bool) :
    |rate m k D x flag -
      score (output E g pub rad retry x flag) (reduce (rand D))| ≤ eta := by
  have ht := point E g pub a (split_low k hk) (split_large k hk) (modulus_split k hk)
    (scale_power k hk) (pow_dvd_pow 2 (bits_fit k hk).1) rfl rad retry B (scales k hk he)
    (narrow idx) (narrow_support_bound idx) (reduce (rand D)) x flag
  refine ht.trans ?_
  unfold NativeTriangle.cost
  exact le_add_of_nonneg_right (by unfold Recycle.cost; positivity)

theorem real (hk : ok) (he : B ≤ 2^idx) (D : offer) (x : Keys) :
    |rate m k D x true - realMean k D| ≤ eta + rho := by
  refine (abs_sub_le _ _ _).trans (add_le_add (cost m k hk he D x true) ?_)
  rw [true_law]
  let f := fun y ↦ fix (rand D) (Restriction.join E Bool (x,y)) (Restriction.join E Bool (x,y))
  have ht := PlantedMasks.uniform_bound (f := f) («g» := fun _ ↦ realMean k D)
    (fun y ↦ real_bound k D (Restriction.join E Bool (x,y)))
  rw [Finset.expect_const Finset.univ_nonempty] at ht
  simp only [f,SparseFlip.genuine,SparseFlip.atNoise] at ht
  exact ht

def test (D : offer) : offer := projected m k (rand D)

theorem ideal_score (D : offer) : score fair (test m k D) = score fair D := by
  rw [test,uniform,fair_rotation]

theorem linear (hk : ok) (he : B ≤ 2^idx) (D : offer) (x : Keys) :
    |rate m k D x false - score fair D| ≤ eta + SparseBlank.error k (test m k D) (pad x) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (cost m k hk he D x false) ?_)
  rw [ordinary,← ideal_score m k D]
  exact le_rfl

noncomputable def budget (P : Polynomial ℕ) :=
  queryPoly (queryPoly (SparseFlip.budget P))

theorem gates (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) :
    Mixture wire (test m k D) ((budget P).eval k) :=
  project_gates m k _ _ (SparseFlip.random_gates k P D hD)

theorem efficient (hk : ok) (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) :
    Mixture (NativeTriangle.signals m k) (observer m k D)
      ((NativeTriangle.budget (SparseFlip.budget P)).eval k) :=
  NativeTriangle.efficient m k hk _ _ (SparseFlip.random_gates k P D hD)

end

/-! ## A fixed distribution of hidden vectors -/

section

open NativeTriangle (DimFamily)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "Tr" => NativeTriangle.Table m k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "eta" => NativeTriangle.cost m k
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k

variable {S : Type} [Fintype S] (X : S → Bits (m.len k))

noncomputable def gap (F : Tr → ProbComp Bool) :=
  |𝔼 s, (score (view m k (X s) true) F - score (view m k (X s) false) F)|

theorem compare [Nonempty S] (hk : ok) (he : B ≤ 2^idx) (D : offer) :
    |adv D - gap m k X (observer m k D)| ≤
      (eta + rho) + ((𝔼 s, SparseBlank.error k D s) +
        (eta + 𝔼 s, SparseBlank.error k (test m k D) (pad (X s)))) := by
  have hr := PlantedMasks.uniform_bound (f := fun s ↦ rate m k D (X s) true)
    («g» := fun _ ↦ realMean k D) (fun s ↦ real m k hk he D (X s))
  rw [Finset.expect_const Finset.univ_nonempty,abs_sub_comm] at hr
  have hz : |(𝔼 s, rate m k D (X s) false) - score fair D| ≤
      eta + 𝔼 s, SparseBlank.error k (test m k D) (pad (X s)) := by
    have ht := Finset.abs_expect_le Finset.univ (fun s ↦ rate m k D (X s) false - score fair D)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at ht
    refine ht.trans ?_
    have hh := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ linear m k hk he D (X s))
    rwa [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  rw [NativeHints.advantage_eq,gap,Finset.expect_sub_distrib,Finset.expect_sub_distrib]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add hr ?_)
  rw [abs_sub_comm] at hz
  exact (abs_sub_le _ _ _).trans (add_le_add (SparseBlank.mean k D id) hz)

end

/-! ## Equivalence and sufficient table security with hidden supports -/

section

open NativeTriangle (DimFamily)
variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)]
variable (X : ∀ i, S i → Bits (m.len i))

def Ready := ∀ᶠ i in atTop, Nonempty (S i) ∧ ∃ (j : ℕ)
    (U : S i → Finset (Fin (dimension i))),
    SparseBlank.Applies i (S i) j U ∧
      ∀ x, Core.pad (NativeTriangle.split m i) (X i x) = SparseFlip.indicator (U x)

def Secure : Prop :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, NativeTriangle.Table m i → ProbComp Bool),
    (∀ᶠ i in atTop, Mixture (NativeTriangle.signals m i) (F i) (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal (gap m i (X i) (F i)))

theorem small_difference (hl : Hard twoWidths) (hx : Ready m X) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        gap m i (X i) (observer m i (D i))|) := by
  obtain ⟨ε,he,h⟩ := SparseBlank.full hl P
  obtain ⟨δ,hd,hu⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl (SparseFlip.budget (budget P))
  have ht := NativeTriangle.cost_small m
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add ht SparseFlip.small_loss)
    (negligible_ofReal_add he (negligible_ofReal_add ht (SparseBlank.price_small hd))))
  filter_upwards [h,hu,hx,smaller,NativeTriangle.narrow_eventually] with i hi hv hr hw hn
  obtain ⟨_,j,U,ha,hs⟩ := hr
  apply ENNReal.ofReal_le_ofReal
  refine (compare m i (X i) hw hn (D i)).trans (add_le_add le_rfl
    (add_le_add (hi _ (hD i)) (add_le_add le_rfl ?_)))
  simp only [hs]
  exact SparseBlank.sparse i (budget P) hv U ha.1 ha.2.1 (fun _ ↦ ())
    (by simpa only [Fintype.card_unit] using ha.2.2) (fun _ ↦ test m i (D i))
    (fun _ ↦ gates m i P _ (hD i))

theorem circular_iff (hl : Hard twoWidths) (hx : Ready m X) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap m i (X i) (observer m i (D i)))) := by
  constructor <;> intro h P D hD
  all_goals
    refine negligible_of_le ?_ (negligible_ofReal_add (h P D hD)
      (small_difference m X hl hx P D hD))
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith only [le_abs_self (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (D i) - gap m i (X i) (observer m i (D i))),
      neg_le_abs (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (D i) - gap m i (X i) (observer m i (D i)))]

theorem sufficient (hl : Hard twoWidths) (hx : Ready m X) (h : Secure m X) : Circular := by
  refine (circular_iff m X hl hx).mpr ?_
  intro P D hD
  exact h (NativeTriangle.budget (SparseFlip.budget P)) (fun i ↦ observer m i (D i))
    (smaller.mono (fun i hi ↦ efficient m i hi P _ (hD i)))

end

end FormalProof4FHE.LWE.GSWOneCircular.BareTriangle
