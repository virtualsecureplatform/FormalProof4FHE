import FormalProof4FHE.LWE.GSWOneCircularReindexedBlockPrice

/-! # Stored GSW security on smaller blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReindexedBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open Tangent.Clique.Direct.Flip.Original (size)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open PrecisionBudget (span)
open FreeSet (index)

/-! ## A choice of index for every constant factor -/

section
variable (p k : ℕ)
local notation "a" => 4*(p+1)
local notation "L" => span k

def shrink := 2^(L/a) - 1

theorem successor : shrink p k + 1 = 2^(L/a) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

theorem shortened : span (shrink p k) = L/a := by
  change Nat.log 2 (shrink p k + 1) = _
  rw [successor,Nat.log_pow (by decide : 1 < 2)]

theorem lower : shrink p k ≤ k := by
  apply Nat.le_of_succ_le_succ
  change shrink p k + 1 ≤ k+1
  rw [successor]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero k))

theorem scale : Scale (3*a) (shrink p) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (2*a))] with i hi
  refine ⟨lower p i,?_⟩
  have hm : 2 ≤ span i / a :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (hi.trans (ShortIndex.log_bound i))
  have he : 2^2 ≤ shrink p i + 1 := by
    rw [successor]
    exact Nat.pow_le_pow_right (by decide) hm
  have h₁ : span i + 1 ≤ (span i/a + 1)*a := by
    rw [add_mul,one_mul,mul_comm _ (4*(p+1))]
    have := Nat.mod_add_div (span i) (4*(p+1))
    have := Nat.mod_lt (span i) (show 0 < 4*(p+1) by positivity)
    omega
  have h₂ : 2^(span i/a + 1) ≤ (shrink p i)^3 := by
    rw [pow_succ,← successor]
    have hs : 3 ≤ shrink p i := by omega
    nlinarith [Nat.mul_le_mul_left ((shrink p i)^2) hs]
  have hk : i+1 < 2^(span i+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ((Nat.le_succ i).trans hk.le).trans ?_
  refine (Nat.pow_le_pow_right (by decide) h₁).trans ?_
  rw [pow_mul 2,pow_mul (shrink p i) 3]
  exact Nat.pow_le_pow_left h₂ _

end

/-! ## Stored-key security on any constant fraction of the old block size -/

section
variable (p : ℕ)

theorem factor : ∀ᶠ k in atTop, (p+1)*aux (shrink p k) ≤ aux k := by
  filter_upwards [(FreeSet.growing.comp (grows (scale p))).eventually (eventually_ge_atTop 1)]
    with k hr
  have hl : 4*(p+1)*span (shrink p k) ≤ span k := by
    rw [shortened]
    exact Nat.mul_div_le _ _
  have he : rounds (shrink p k) ≤ rounds k := Nat.log_mono_right
    (Nat.log_mono_right (Nat.succ_le_succ (lower p k)))
  change 1 ≤ rounds (shrink p k) at hr
  unfold aux
  refine le_trans ?_ (Nat.mul_le_mul_left _ (FreeSet.below k))
  calc
    _ ≤ (p+1) * (2 * rounds k * (4 * (span (shrink p k) * rounds k))) := by
      have hw := FreeSet.above _ hr
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ he)
        (hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))))
    _ = 2 * rounds k * (4*(p+1)*span (shrink p k) * rounds k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem few (hl : regular) (P J : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, NativeTag.OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, ∃ T, aux i ≤ (p+1)*T.card ∧ BodyLabels.Few i T (J.eval i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure (scale p) hl P J F hf ?_
  filter_upwards [factor p,ht] with i hi he
  obtain ⟨T,hT,hh⟩ := he
  exact ⟨T,le_of_mul_le_mul_left (hi.trans hT) (by positivity),hh⟩

theorem family (hl : regular) :
    Operational.Reusable noise ∧
    ∀ P J : Polynomial ℕ, ∀ F : Observers,
      (∀ᶠ i in atTop, NativeTag.OnMasks i (F i) (P.eval i)) →
      (∀ᶠ i in atTop, ∃ T, aux i ≤ (p+1)*T.card ∧ BodyLabels.Few i T (J.eval i) (F i)) →
      DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,fun P J F ↦ few p hl P J F⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ReindexedBlock
