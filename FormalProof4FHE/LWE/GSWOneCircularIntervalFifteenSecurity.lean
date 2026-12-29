import FormalProof4FHE.LWE.GSWOneCircularIntervalFifteenConditional

/-! # Reusable interval GSW security through degree fifteen -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalFifteen
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (gadgetBlock signal_product at_level at_public)
open PrecisionGates (Positions heavy Avoids reads atPair)
open NativePublic (run)
open NativeParity (offset offset_run)
open OuterLWE (value Close)
open IntervalCover (noise radiusAt)
open IntervalDepth (law real_law zero_law)
open NativeInterior (tagged)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open Switch.Slice (whole)

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "S" => StoredParity.Circuit.wires k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "D₀" => aux k

def Limited (F : offer) := ∃ b, Mixture S F b ∧ FreeSet.Fits k b

theorem upper (hk : FreeSet.Ready k) {b : ℕ} (hb : FreeSet.Fits k b) : b ≤ (k+1)^16 := by
  have hm : 0 < FreeSet.amount k := by
    have hr : 0 < FreeSet.rounds k := hk.2.1
    unfold FreeSet.amount
    positivity
  have hh : b + 1 ≤ 64*FreeSet.amount k*(b+1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  unfold FreeSet.Fits at hb
  refine (Nat.le_succ b).trans (hh.trans (hb.trans ?_))
  rw [show (k+1)^16 = (k+1)*(k+1)^15 from pow_succ' _ _]
  exact Nat.mul_le_mul_right _ (Nat.log_lt_self 2 (Nat.succ_ne_zero k)).le

theorem finite (hk : FreeSet.Ready k) {F : offer} (hf : Limited k F) {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} ((k+1)^16) → Close k µ (pureD f) D₀ ε) :
    bias k mark F ≤ restoration k + price k ε ∧ bias k 0 F ≤ price k ε := by
  obtain ⟨b,hF,hb⟩ := hf
  have h (f : view → Bool) (hu : Builds S {f} b) :=
    conditional k hk hb hu (hc f (hu.budget (upper k hk hb)))
  exact ⟨pure_bound k hF mark (fun f hu ↦ (h f hu).1),pure_bound k hF 0 (fun f hu ↦ (h f hu).2)⟩

end

open DigitSlice (Observers)

/-- A single rate applies to every randomized observer in the stated
gate budget, including tests of all the same-key public rows. -/
theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : ViewObserver i, Limited i F →
        bias i (stamp (native i) (publicSamples i)) F + bias i 0 F ≤ ε i := by
  obtain ⟨δ,hd,h⟩ := OuterLWE.family hl ((Polynomial.X+1)^16)
  have hp := price_small hd
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add restoration_small hp) hp,?_⟩
  filter_upwards [FreeSet.ready] with i hi
  intro F hF
  have hh := finite i hi hF (ε := δ i) (by
    simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using h i)
  exact add_le_add hh.1 hh.2

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (F : Observers) (hf : ∀ᶠ i in atTop, Limited i (F i)) : DigitSlice.Secure noise F := by
  obtain ⟨ε,he,h⟩ := uniform hl
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hf] with i hi ht
  exact ENNReal.ofReal_le_ofReal ((compare i (F i)).trans (hi _ ht))

theorem polynomial (P : Polynomial ℕ) (F : Observers)
    (hp : P.natDegree ≤ 15) (hf : Small F P) : ∀ᶠ i in atTop, Limited i (F i) := by
  filter_upwards [FreeSet.through (P.eval 1)] with i hi
  refine ⟨P.eval i,hf i,?_⟩
  unfold FreeSet.Fits at hi ⊢
  exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Operational.growth_bound P hp i))).trans hi

/-- The GSW distribution, noise, public rows and reusable correctness
are those of the existing interval family throughout. Only the ordinary
binary LWE assumption is made at the auxiliary parameters. -/
theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧ Operational.Through noise 15 :=
  ⟨Operational.interval_correct,fun P F hp hf ↦ secure hl F (polynomial P F hp hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.IntervalFifteen
