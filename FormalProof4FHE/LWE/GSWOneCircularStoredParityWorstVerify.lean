import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackPointGate
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstGates

/-! # Conditional verification under a fixed secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

open Correction.Affine.Rigidity.Public (verify)
open Correction.Affine.Rigidity.Public.Rows (cost accepts separated index available margin_rows
  cost_nonneg collisions)
open Correction.Affine.Digits.Feedback.Point (gate)

theorem valid (x : Batch k) (hx : x ∈ support (fixedKey (fresh k) s)) :
    StoredParity.check (native k) (publicSamples k) (wideRadius k) x s = true := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,mem_support_bind_iff,
    support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨A,_,e,he,rfl⟩ := hx
  rw [StoredParity.check,decide_eq_true_eq]
  intro i
  change (LatticeCrypto.centeredRepr ((StoredParity.center (native k)
    (publicSamples k) A s + e) i - StoredParity.center (native k) (publicSamples k) A s i)).natAbs ≤ _
  rw [Pi.add_apply,add_sub_cancel_left]
  exact fresh_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)

theorem passes_prefix (x : Batch k)
    (hx : StoredParity.check (native k) (publicSamples k) (wideRadius k) x s = true) :
    accepts k x s := by
  rw [StoredParity.check,decide_eq_true_eq] at hx
  intro j
  have hz : StoredParity.signal (native k) (publicSamples k) s (index k j) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _ (Fin.castLE (available k) j)
  simpa only [Function.comp_apply,Pi.sub_apply,StoredParity.center,Pi.add_apply,hz,add_zero] using hx (index k j)

theorem conditional_cost (hk : 3 ≤ k) :
    expectation (fixedKey (fresh k) s) (fun x ↦ cost k (s,x)) ≤ (1/2:ℝ)^k := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,
    Correction.Affine.Rigidity.Public.Rows.cost,expectation_const]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact margin_rows k hk

theorem correct_gate (x : Batch k) (hx : x ∈ support (fixedKey (fresh k) s))
    (hc : cost k (s,x) < 1) :
    gate k f (save x) = if f (save x) = s then s else fun _ ↦ false := by
  have hv := valid k s x hx
  unfold gate verify
  rw [readView_storeTranscript]
  by_cases h : f (save x) = s
  · simp [h,hv]
  have hh : StoredParity.check (native k) (publicSamples k) (wideRadius k) x (f (save x)) ≠ true :=
    fun ht ↦ hc.not_ge (separated k x s _ (passes_prefix k s x hv) (passes_prefix k _ x ht) (Ne.symm h))
  rw [ite_eq_right hh,ite_eq_right h]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
