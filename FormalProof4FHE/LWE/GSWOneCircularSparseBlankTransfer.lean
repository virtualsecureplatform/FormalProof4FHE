import FormalProof4FHE.LWE.GSWOneCircularSparseBlankUniform

/-! # Reduction to the unmodified fresh key with a hidden sparse secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SparseBlank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)


open GSWBinaryRandomization (transformTranscript)
open IntervalCover.Circuit.Gates.Decode (unpack)
open HiddenPositions (Choices reachNear Enough)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst (loss inverse_flip)

open SparseFlip (indicator flipped shift shift_gates randomize random_gates real_bound)
open HiddenPositions (key risk)
open ProjectionTest (label)

/-! ## The same fresh key game under an arbitrary distribution of secret supports -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "fix" => observe k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "set" => Finset (Fin (dimension k))

local notation "m" => atRoot k

variable {S : Type} [Fintype S]

noncomputable def gap (X : S → Ks) (D : offer) :=
  |𝔼 x, (fix D (X x) (X x) - fix D (X x) (blank k))|

theorem mean {A : Type} [Fintype A] [Nonempty A] (D : offer) (X : A → Ks) :
    |(𝔼 x, fix D (X x) (blank k)) - score fair D| ≤ 𝔼 x, error k D (X x) := by
  unfold error
  have ht := Finset.abs_expect_le Finset.univ
    (fun x ↦ fix D (X x) (blank k) - score fair D)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

theorem compare [Nonempty S] (D : offer) (X : S → Ks) :
    |adv D - gap k X (randomize k D)| ≤
      loss k + ((𝔼 s, error k D s) + 𝔼 x, error k (randomize k D) (X x)) := by
  have hb := mean k D id
  have hs := mean k (randomize k D) X
  rw [SparseFlip.fair_rotation] at hs
  have hr := PlantedMasks.uniform_bound
    (f := fun x ↦ fix (randomize k D) (X x) (X x)) (g := fun _ ↦ 𝔼 s, fix D s s)
    (fun x ↦ real_bound k D (X x))
  rw [Finset.expect_const Finset.univ_nonempty,abs_sub_comm] at hr
  rw [advantage_eq,gap,Finset.expect_sub_distrib,Finset.expect_sub_distrib]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add hr ?_)
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans (add_le_add hb hs)

def Applies (S : Type) [Fintype S] (j : ℕ) (U : S → (set)) :=
  (∀ x, (U x).card ≤ j) ∧ Function.Injective U ∧
    Enough k (twoWidths m) j (Fintype.card S) 1

theorem all (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Type) [Fintype S] [Nonempty S] (j : ℕ)
        (U : S → Finset (Fin (dimension i))) (D : ViewObserver i),
        Applies i S j U → Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        |advantage (native i) (dimension i) (publicSamples i) (fresh i) D -
          gap i (indicator ∘ U) (randomize i D)| ≤ ε i := by
  obtain ⟨ε,he,h⟩ := full hl P
  obtain ⟨δ,hd,hu⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl
    (SparseFlip.budget (SparseFlip.budget P))
  refine ⟨_,negligible_ofReal_add SparseFlip.small_loss
    (negligible_ofReal_add he (price_small hd)),?_⟩
  filter_upwards [h,hu] with i hi hv
  intro S _ _ j U D ha hD
  refine (compare i D (indicator ∘ U)).trans
    (add_le_add le_rfl (add_le_add (hi D hD) ?_))
  exact sparse i (SparseFlip.budget P) hv U ha.1 ha.2.1 (fun _ ↦ ())
    (by simpa only [Fintype.card_unit] using ha.2.2) (fun _ ↦ randomize i D)
    (fun _ ↦ random_gates i P D hD)

end

/-! ## Transfer from a sparse secret without auxiliary inputs -/

section

variable {S : ℕ → Type} [∀ i, Fintype (S i)]
variable (U : ∀ i, S i → Finset (Fin (dimension i)))

def Admissible := ∀ᶠ i in atTop, Nonempty (S i) ∧ ∃ j, Applies i (S i) j (U i)

def Secure : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal (gap i (indicator ∘ U i) (D i)))

theorem iff_tests (hl : Hard twoWidths) (hu : Admissible U) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (indicator ∘ U i) (randomize i (D i)))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh⟩ := all hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) he)
    filter_upwards [hh,hu] with i hi hr
    obtain ⟨_,j,hj⟩ := hr
    have ht := hi (S i) j (U i) (D i) hj (hD i)
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2]

theorem sufficient (hl : Hard twoWidths) (hu : Admissible U) (h : Secure U) : Circular := by
  refine (iff_tests U hl hu).mpr ?_
  intro P D hD
  exact h (SparseFlip.budget P) (fun i ↦ randomize i (D i)) (fun i ↦ random_gates i P _ (hD i))

def support (k : ℕ) : Choices (dimension k) (reachNear k) → Finset (Fin (dimension k)) :=
  Subtype.val

theorem allowed : Admissible support := by
  filter_upwards [HiddenPositions.room] with i hi
  have ht := hi.1
  refine ⟨exists_support i (by omega),reachNear i,fun x ↦ (HiddenPositions.size x).le,
    Subtype.val_injective,?_⟩
  exact weaken i (hi.2 _ le_rfl (by omega)) Nat.one_le_two_pow

theorem circular_iff (hl : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        (gap i (fun x : Choices (dimension i) (reachNear i) ↦ indicator x.val)
          (randomize i (D i)))) :=
  iff_tests support hl allowed

/-- A sufficient remaining game uses an ordinary fresh key with uniform
support of size 2(k+1). The observer receives the stored key alone. -/
theorem of_sparse (hl : Hard twoWidths) (h : Secure support) : Circular :=
  sufficient support hl allowed h

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseBlank
