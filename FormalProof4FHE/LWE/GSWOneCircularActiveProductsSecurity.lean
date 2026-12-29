import FormalProof4FHE.LWE.GSWOneCircularActiveProductsColumns

/-! # The remaining comparison after interval flooding -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveProducts
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open NativePatch (patch patch_offset mask_slot public_slot body_slot)
open NativeHints (address_pair address_body address_public)
open ActiveSet (remove sample gap Full)
open IntervalDepth (observe)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux amount)
open DigitSlice (Observers)
open IntervalBits (high low Live loss)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

local notation "w" => width (FreeSet.index k)

noncomputable def cutGap (F : offer) :=
  |score realView F - score (sample k (correction k)) F|

theorem compare (F : offer) : |gap k F - cutGap k F| ≤ loss k w := by
  unfold gap cutGap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact distance k F

end

open GSWQuadraticPreimageGSW
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem loss_small :
    negligible (fun i ↦ ENNReal.ofReal (loss i (width (FreeSet.index i)))) := by
  refine negligible_of_eventuallyLE ?_ (scaled rowPolynomial (scaled (IntervalBits.factor+2)
    FreeSet.decay))
  filter_upwards [IntervalCover.eventually_ready] with i hi
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (IntervalBits.loss_bound i hi
    (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) 2))

theorem uniform (hl : regular) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) →
        |score (sample i (correction i)) F -
          score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) F| ≤ ε i := by
  obtain ⟨δ,hd,h⟩ := ActiveSet.uniform hl P
  refine ⟨_,negligible_ofReal_add loss_small hd,?_⟩
  filter_upwards [h] with i hi
  exact fun F hf ↦ (abs_sub_le _ (score (sample i (remove i)) F) _).trans
    (add_le_add (distance i F) (hi F hf))

def Stable := ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
  negligible (fun i ↦ ENNReal.ofReal (cutGap i (F i)))

theorem observer (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦ ENNReal.ofReal (cutGap i (F i))) :=
  (ActiveSet.observer hl P F hf).trans (ActiveSet.negligible_iff loss_small
    (Eventually.of_forall fun i ↦ compare i (F i)))

theorem full_iff (hl : regular) : Full ↔ Stable :=
  ⟨fun h P F hf ↦ (observer hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (observer hl P F hf).mpr (h P F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.ActiveProducts
