import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionChange

/-! # Averaging simultaneous bit flips -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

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

local notation "tol" => tolerance k
local notation "lhsBit" i:arg => left k l i
local notation "rhsBit" i:arg => right k l i

noncomputable def agree (j : Fin n) : Event :=
  fun s _ t _ _ ↦ flag (s j = t j)

def pivot (j : Fin n) (G : Event) : Event :=
  fun s e t u A ↦ G (toggle j s) e (toggle j t) u A

theorem pivot_eq (j : Fin n) (G : Event) : avg ρ (pivot j G) = avg ρ G := by
  unfold pivot
  rw [mean_flip ρ j (fun s e t u A ↦ G s e (toggle j t) u A)]
  apply Finset.expect_congr rfl
  intro s _
  apply congrArg (expectation _)
  funext e
  exact Fintype.expect_equiv (toggle j) _ _ (fun _ ↦ rfl)

theorem fair (j : Fin n) : avg ρ (agree j) = 1/2 := by
  have hh : avg ρ (agree j) + avg ρ (agree j) = 1 := by
    conv_lhs => rhs; rw [← mean_flip ρ j (agree j)]
    rw [← mean_add]
    have he (s t : Secret l) : flag (s j = t j) + flag (toggle j s j = t j) = 1 := by
      have hu : toggle j s j = !s j := by simp [toggle]
      rw [hu]
      cases s j <;> cases t j <;> norm_num [flag]
    simp only [avg,agree,he,Finset.expect_const Finset.univ_nonempty,expectation_const]
  linarith

noncomputable def motion (h : Room) (i : Active) (F : TrialRow) : Event :=
  fun s e t u A ↦
    let G := fun a b ↦ F (plant (lhsBit i) A a b e u)
    flag (s (rhsBit i) = t (rhsBit i) ∧
      large k h i s t (G s t) (G (toggle (rhsBit i) s) (toggle (rhsBit i) t)))

noncomputable def errors (h : Room) (i : Active) (F : TrialRow) : Event :=
  fun s e t u A ↦ lowerError k h i F s e t u A + upperError k h i F s e t u A

theorem count_moves (hk : 1 ≤ k) (h : Room) (i : Active) (F : TrialRow)
    (s : Secret l) (e : Err) (t : Secret l) (u : Err) (A : Pad l) :
    agree (rhsBit i) s e t u A ≤ motion k h i F s e t u A +
      (errors k h i F s e t u A + pivot (rhsBit i) (errors k h i F) s e t u A) := by
  let G := fun a b ↦ F (plant (lhsBit i) A a b e u)
  have he := fun (hs : s (rhsBit i) = t (rhsBit i)) ↦
    movement k hk h i s t hs (G s t) (G (toggle (rhsBit i) s) (toggle (rhsBit i) t))
  simp only [G,jointOK] at he
  simp only [agree,motion,errors,lowerError,upperError,pivot,flag]
  split_ifs <;> first | norm_num1; done | grind

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
