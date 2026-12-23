import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanFlat

/-! # One-sided errors for the diagonal parity -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

variable (d : View k → Bool)

noncomputable def loss :=
  live k (fun v ↦ oddBit k f v && !d v) + flat k (fun v ↦ d v && !oddBit k f v)

theorem parity_bound (F : ∀ i, Guess i) (hk : 2 ≤ k) :
    wins k (F k) ≤ loss k (F k) d + (|live k d - flat k d| + ((1/2:ℝ)^k + (1/2:ℝ)^k)) := by
  have bit (a b : Bool) : (if a then (1:ℝ) else 0) ≤
      (if a && !b then (1:ℝ) else 0) + (if b then (1:ℝ) else 0) := by
    cases a <;> cases b <;> norm_num
  have h₁ : live k (oddBit k (F k)) ≤
      live k (fun v ↦ oddBit k (F k) v && !d v) + live k d := by
    unfold live
    rw [← expectation_add]
    apply Span.mono_E
    intro x
    exact bit _ _
  have h₂ : flat k d ≤ flat k (fun v ↦ d v && !oddBit k (F k) v) + flat k (oddBit k (F k)) := by
    unfold flat
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro x _
    exact bit _ _
  unfold loss
  linarith only [h₁,h₂,(abs_le.mp (live_close k hk F)).1,flat_small k (F k) hk,
    le_abs_self (live k d - flat k d)]

theorem loss_zero (F : ∀ i, Guess i) (hk : 2 ≤ k) :
    loss k (F k) (fun _ ↦ false) ≤ (1/2:ℝ)^k + wins k (F k) := by
  have he : loss k (F k) (fun _ ↦ false) = live k (oddBit k (F k)) := by
    simp [loss,flat]
  rw [he]
  linarith only [(abs_le.mp (live_close k hk F)).2]

def Readable :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, Guess i),
    (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) →
    ∃ (Q : Polynomial ℕ) (D : ∀ i, View i → Bool),
      (∀ i, Builds (StoredParity.Circuit.wires i) {D i} (Q.eval i)) ∧
      negligible (fun i ↦ ENNReal.ofReal (loss i (F i) (D i)))

theorem circular_iff_readable (hl : Hard dimension) : Circular ↔ Readable := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h P F hf
    refine ⟨0,fun _ _ ↦ false,fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _),?_⟩
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      DiscreteGaussianTail.half_pow_negligible (h P F hf))
    filter_upwards [eventually_ge_atTop 2] with i hi
    exact ENNReal.ofReal_le_ofReal (loss_zero i F hi)
  intro h P F hf
  obtain ⟨Q,D,hd,hn⟩ := h P F hf
  have he := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn (negligible_ofReal_add
    (test_secure hl Q D hd) (negligible_ofReal_add he he)))
  filter_upwards [eventually_ge_atTop 2] with i hi
  exact ENNReal.ofReal_le_ofReal (parity_bound i (D i) F hi)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
