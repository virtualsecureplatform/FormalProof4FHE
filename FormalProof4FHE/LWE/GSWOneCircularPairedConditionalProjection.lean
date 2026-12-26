import FormalProof4FHE.LWE.GSWOneCircularPairedConditionalIndependent

/-! # Conditional comparison of the output of the projection -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedConditional

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard width)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open StoredParity.Circuit (Circular)
open NativeCoupled (mirror layout unwrap unfoldMask response sample)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open NativeLinearHint (offset coeffs combine test)
open Sketch (accept)
open Extrapolate (score)
open BoundedMoment

/-! ## The diagonal and independent responses at a fixed first secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "η" => medium k
local notation "Target" => offset k
local notation "Profile" D:arg => PairedAverage.response k (offset k) (test k D)
local notation "half" k:arg => (1 / 2 : ℝ)^k

open PairedAverage (sampled profile_unit mean_unit)
open NativeMeasure (law self)
open NativeConditional (difference)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open NativeLinearHint (rate)

noncomputable def base (D : offer) (s : K) := 𝔼 X, 𝔼 u, (Profile D) s X u

theorem uniform_projection (D : offer) (s : K) :
    |(𝔼 t, sampled (Profile D) s t) - base k D s| ≤ half k := by
  let G := Fin (cubic k) → ZMod (modulus k)
  have hc : Fintype.card Unit * Fintype.card G * 2^(2*k) ≤ 2^N := by
    simpa only [G,Fintype.card_unit,one_mul,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      using PairedAverage.room k
  have h := PairedCompression.extract k (fun _ : K ↦ ()) hc
    (fun _ ↦ (Profile D) s) (fun _ ↦ profile_unit _ _ _ _ s)
  simp only [Finset.expect_const Finset.univ_nonempty] at h
  exact h

def Close (D : offer) (ε : ℝ) :=
  ∀ s t, |sample η Target (test k D) s t - sampled (Profile D) s t| ≤ ε

theorem score_unit {A : Type} (X : ProbComp A) (D : A → ProbComp Bool) : |score X D| ≤ 1 := by
  unfold score
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem baseline (D : offer) {ε : ℝ} (hd : Close k D ε) :
    (𝔼 s, |base k D s - score idealView D|) ≤ half k + (ε + 4 * half N) := by
  have hp : 0 ≤ ε :=
    (abs_nonneg _).trans (hd (fun _ ↦ false) (fun _ ↦ false))
  have hu (s t : K) : |sampled (Profile D) s t| ≤ 1 :=
    mean_unit _ fun X ↦ profile_unit _ _ _ _ _ _ _
  have hv := score_unit idealView D
  have he (s t : K) (hs : ∃ j, s j = true) (ht : t ≠ s) :
      |sampled (Profile D) s t - score idealView D| ≤ ε := by
    have hh := hd s t
    rw [distinct k Target D s t hs ht,abs_sub_comm] at hh
    exact hh
  refine le_trans ?_ (add_le_add le_rfl (exceptions _ hu _ hv hp he))
  rw [← Finset.expect_const (s := (Finset.univ : Finset K)) Finset.univ_nonempty (half k),
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add (by rw [abs_sub_comm]; exact uniform_projection k D s)
      le_rfl)

theorem diagonal (hk : 4 ≤ k) (D : offer) {ε : ℝ} (hd : Close k D ε) (s : K) :
    |sampled (Profile D) s s - law k (self k) s D| ≤ ε + rate k := by
  have hh := NativeLinearHint.given k hk D s
  rw [observe_mark] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add (by rw [abs_sub_comm]; exact hd s s) hh)

end

/-! ## Two-sided mean absolute comparison at fixed dimension -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Profile" D:arg => PairedAverage.response k (offset k) (test k D)
local notation "half" k:arg => (1 / 2 : ℝ)^k

open NativeMeasure (law self)
open NativeConditional (difference gap)
open PairedBits (conditional)
open NativeLinearHint (rate)
open PairedAverage (sampled)

theorem finite (hk : 4 ≤ k) (D : offer) {ε : ℝ} (hd : Close k D ε) :
    |conditional (Profile D) - gap k (self k) D| ≤
      (ε + rate k) + (half k + (ε + 4 * half N)) := by
  refine le_trans ?_ (add_le_add le_rfl (baseline k D hd))
  rw [conditional,gap,← Finset.expect_sub_distrib,
    ← Finset.expect_const (s := (Finset.univ : Finset K)) Finset.univ_nonempty (ε + rate k),
    ← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  exact PairedAverage.distance (sampled (Profile D) s s) (base k D s)
    (law k (self k) s D) (score idealView D) (diagonal k hk D hd s) le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedConditional
