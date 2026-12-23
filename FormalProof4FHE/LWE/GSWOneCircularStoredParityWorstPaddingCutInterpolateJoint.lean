import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutInterpolateAverage

/-! # An exact average over the two explanations -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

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


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

open Rounded.Adaptive (reroute move)

local notation "Event" => Secret l → (Err) → Secret l → (Err) → Pad l → ℝ

noncomputable def lowerError (h : Room) (i : Active) (F : TrialRow) : Event :=
  fun s e t u A ↦
    let o := left k l i
    flag (¬ Roll.accurate k h i.val (clear o s) (F (plant o A s t e u)))

noncomputable def upperError (h : Room) (i : Active) (F : TrialRow) : Event :=
  fun s e t u A ↦
    let o := left k l i
    flag (¬ Roll.accurate k h i.val (raised o t) (F (plant o A s t e u)))

theorem both (h : Room) (i : Active) (F : TrialRow)
    (s : Secret l) (e : Err) (t : Secret l) (u : Err) (A : Pad l) :
    branch k h i F s e t u A + branch k h i F (toggle (left k l i) s) e t u A =
      lowerError k h i F s e t u A + upperError k h i F t u s e A := by
  let o := left k l i
  have hp : plant o A (toggle o s) t e u = plant o A s t e u := by
    simp only [plant,clear_flip]
  have he : toggle o s o = !s o := by simp [toggle]
  have hh : toggle o (toggle o s) = s := (toggle o).left_inv s
  unfold branch lowerError upperError
  simp only [← show o = left k l i from rfl,hp,orient,he,raised]
  cases hs : s o
  · simp [swapped,show clear o s = s by simp [clear,hs]]
  · rw [add_comm]
    simp [swapped,show clear o s = toggle o s by simp [clear,hs],hh]

theorem mean_errors (h : Room) (i : Active) (F : TrialRow) :
    2*avg ρ (branch k h i F) =
      avg ρ (lowerError k h i F) + avg ρ (upperError k h i F) := by
  have he := congrArg (avg ρ) (funext fun s ↦ funext fun e ↦ funext fun t ↦
    funext fun u ↦ funext fun A ↦ both k h i F s e t u A)
  rw [mean_add,mean_flip,mean_add,transpose ρ (upperError k h i F)] at he
  rwa [two_mul]

theorem bridge (hk : 1 ≤ k) (h : Room) (i : Active)
    {F : TrialRow} {J : Polynomial ℕ} (hf : Fast k F (J.eval k))
    {δ : ℝ} (hd : close ρ l ((price J).eval k) δ) :
    Public.mistake k ρ h i.val (always k F) ≤ avg ρ (branch k h i F) + δ := by
  unfold Public.mistake rate avg
  rw [← Finset.expect_const (ι := Secret l) Finset.univ_nonempty δ,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [← exchange,← expectation_const wide δ,← expectation_add]
  apply Span.mono_E
  intro e
  exact compare k ρ hk h i s e hf hd

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
