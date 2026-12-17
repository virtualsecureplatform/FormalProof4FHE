import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeMass

/-! # Accounting for every queried scalar with a single average -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


def failed (h : Room) (j : Edge k) (f : Family) (C : Offset)
    (s : Secret l) (Y : Batch l) (a : T) :=
  fault k (liftBits k h s) j (accepts k f Y) (C s Y) (answers k f Y) a

noncomputable def riskAt (ρ : Flood) (h : Room) (j : Edge k) (f : Family) (C : Offset) :=
  𝔼 s, 𝔼 A, expectation (ProbComp.sampleIID (count l) (ρ.sample l))
    (fun u ↦ 𝔼 a, flag (failed k h j f C s (observation s A u) a))

noncomputable def queries (m q : ℕ) := wReal*((m:ℝ)*((m*q:ℕ):ℝ))

theorem conditional_bound (hk : 1 ≤ k) (h : Room) (j : Edge k) (m q : ℕ)
    (hm : 1 ≤ m) (hc : w*(2*m*(rootFactor k+rootFactor k))+m ≤ tolerance k)
    (f : Family) (C : Offset) (s : Secret l) (Y : Batch l) :
    (𝔼 X, flag (loss k h j (trial k m q f X) s False Y)) ≤
      queries k m q * (𝔼 a, flag (failed k h j f C s Y a)) := by
  refine le_trans ?_ ((error_bound k m q (failed k h j f C s Y)).trans_eq ?_)
  · apply Finset.expect_le_expect
    intro X _
    by_cases hx : wrongPoint k m q (failed k h j f C s Y) X
    · rw [show flag (wrongPoint k m q (failed k h j f C s Y) X) = 1 by simp [flag,hx]]
      unfold flag
      split <;> norm_num
    have hn : ¬loss k h j (trial k m q f X) s False Y := by
      simp only [loss,trial,decide_eq_true_eq]
      split
      · next ht =>
          exact not_not.mpr (correct k hk (liftBits k h s) j m q hm hc
            (accepts k f Y) X (C s Y) (answers k f Y) ht hx)
      simp
    simp only [flag,ite_eq_right hn,ite_eq_right hx,le_refl]
  simp only [queries,mul_assoc]

theorem average_bound (ρ : Flood) (hk : 1 ≤ k) (h : Room) (j : Edge k) (m q : ℕ)
    (hm : 1 ≤ m) (hc : w*(2*m*(rootFactor k+rootFactor k))+m ≤ tolerance k)
    (f : Family) (C : Offset) :
    (𝔼 X, mistake k ρ h j (trial k m q f X)) ≤ queries k m q * riskAt k ρ h j f C := by
  unfold mistake rate riskAt
  rw [Finset.expect_comm,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  rw [Finset.expect_comm,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro A _
  rw [← exchange,← expectation_const_mul]
  apply Span.mono_E
  intro e
  exact conditional_bound k hk h j m q hm hc f C s (observation s A e)

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
