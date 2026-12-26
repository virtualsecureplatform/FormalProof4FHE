import FormalProof4FHE.LWE.GSWOneCircularNativeHoldFilter

/-! # Hiding a chosen control in a fresh same-key bootstrapping key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHold
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "target" => stamp (native k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
attribute [local instance] NativeFlip.dim_ne

abbrev Index := ∀ i, Fin (dimension i)

def Ideal :=
  ∀ (P : Polynomial ℕ) (d : ∀ k, ViewObserver k), Small d P → ∀ j : Index,
    negligible (fun k ↦ ENNReal.ofReal |mean k (d k) (omitAt k (j k))|)

def Stable :=
  ∀ (P : Polynomial ℕ) (d : ∀ k, ViewObserver k), Small d P → ∀ j : Index,
    negligible (fun k ↦ ENNReal.ofReal |change k (d k) (j k) (omitAt k (j k))|)

def translate (d : ∀ i, ViewObserver i) (z : ∀ i, HelperEntropy.Observation i) :=
  fun i ↦ shifted i (d i) (z i)

theorem translate_small (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (z : ∀ i, HelperEntropy.Observation i) : Small (translate d z) (queryPoly P) :=
  fun i ↦ shifted_gates i P _ (hd i) _

theorem ideal_of_circular (hl : Hard dimension) (hc : Circular) : Ideal := by
  intro P d hd j
  choose z hz using fun i ↦ omitted_bound i (d i) (j i)
  have he := NativeFlip.real_to_ideal hl hc _ _ (translate_small P d hd z)
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add he he)
  simpa only [mean_real,translate] using hz i

theorem stable_of_ideal (h : Ideal) : Stable := by
  intro P d hd j
  have he := h _ _ (translate_small P d hd (fun i ↦ gadget i (j i))) j
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (abs_sub _ _))
    (negligible_ofReal_add he (h P d hd j))

theorem increment_bound (d : offer) :
    ∃ j : Fin N, |score (NativeUnit.incremented k) d - score realView d| ≤ |change k d j id| := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |change k d i id|)
    Finset.univ_nonempty
  refine ⟨j,?_⟩
  have he : (𝔼 i, change k d i id) = score (NativeUnit.incremented k) d - score realView d := by
    simp only [change,mean_real,shift_ideal,sub_sub_sub_cancel_right,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty,NativeUnit.incremented_score,gadget]
  rw [← he]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    (fun i _ ↦ hj i (Finset.mem_univ _)))

theorem circular_of_stable (hl : Hard dimension) (h : Stable) : Circular := by
  apply (NativeUnit.circular_iff_incremented hl).mpr
  intro P d hd
  choose j hj using fun i ↦ increment_bound i (d i)
  choose z hz using fun i ↦ change_bound i (d i) (j i)
  have he := h _ _ (translate_small P d hd z) j
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ((hj i).trans (hz i)))
    (negligible_ofReal_add he he)

theorem circular_iff_ideal (hl : Hard dimension) : Circular ↔ Ideal :=
  ⟨ideal_of_circular hl,fun h ↦ circular_of_stable hl (stable_of_ideal h)⟩

theorem circular_iff_stable (hl : Hard dimension) : Circular ↔ Stable :=
  ⟨fun hc ↦ stable_of_ideal (ideal_of_circular hl hc),circular_of_stable hl⟩

def assign (i : Fin N) (b : Bool) (s : Ks) : Ks := Function.update s i b

theorem mark_one (i : Fin N) (s : Ks) :
    target (omitAt k i s) + gadget k i = target (assign k i true s) := by
  have h := mark_eq k i (assign k i true s)
  rw [show omitAt k i (assign k i true s) = omitAt k i s by simp [omitAt,assign],
    show assign k i true s i = true by simp [assign],part,ite_eq_left rfl] at h
  exact h.symm

theorem change_eq (d : offer) (i : Fin N) :
    change k d i (omitAt k i) =
      (𝔼 s, observe k d s (assign k i true s)) - 𝔼 s, observe k d s (assign k i false s) := by
  have hm : mean k (shifted k d (gadget k i)) (omitAt k i) = mean k d (assign k i true) :=
    Finset.expect_congr rfl fun s _ ↦ bias_translate k d _ _ _ _ (mark_one k i s)
  rw [change,hm,mean_eq,mean_eq,sub_sub_sub_cancel_right]
  rfl

/-- Only control i is a challenge encryption. The other messages are
the corresponding bits of the actual encryption key. -/
def challenge (i : Fin N) (b : Bool) : ProbComp (StoredParity.Circuit.View k) := do
  let s ← $ᵗ Ks
  NativeHints.translated k s (target (assign k i b s))

theorem challenge_score (d : offer) (i : Fin N) (b : Bool) :
    score (challenge k i b) d = 𝔼 s, observe k d s (assign k i b s) := by
  simp only [NativeHints.as_message,score,challenge,bind_assoc,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]

theorem circular_iff_challenge (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ k, ViewObserver k), Small d P → ∀ j : Index,
      negligible (fun k ↦ ENNReal.ofReal |score (challenge k (j k) true) (d k) -
        score (challenge k (j k) false) (d k)|) := by
  rw [circular_iff_stable hl,Stable]
  simp only [challenge_score,change_eq]

end FormalProof4FHE.LWE.GSWOneCircular.NativeHold
