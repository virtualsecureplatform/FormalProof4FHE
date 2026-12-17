import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutInterpolateHybrid

/-! # Symmetries of the two planted secrets and errors -/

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

noncomputable def avg (G : Event) :=
  𝔼 s, expectation wide (fun e ↦ 𝔼 t, expectation wide (fun u ↦ 𝔼 A, G s e t u A))

theorem transpose (G : Event) :
    avg ρ (fun s e t u A ↦ G t u s e A) = avg ρ G := by
  unfold avg
  simp only [exchange]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro t _
  apply Finset.expect_congr rfl
  intro A _
  exact swap _ _ _

theorem mean_add (G H : Event) :
    avg ρ (fun s e t u A ↦ G s e t u A + H s e t u A) = avg ρ G + avg ρ H := by
  simp only [avg,Finset.expect_add_distrib,expectation_add]

theorem mean_le {G H : Event} (he : ∀ s e t u A, G s e t u A ≤ H s e t u A) :
    avg ρ G ≤ avg ρ H := by
  apply Finset.expect_le_expect
  intro s _
  apply Span.mono_E
  intro e
  apply Finset.expect_le_expect
  intro t _
  apply Span.mono_E
  intro u
  exact Finset.expect_le_expect (fun A _ ↦ he s e t u A)

theorem clear_flip (o : Fin n) (s : Secret l) : clear o (toggle o s) = clear o s := by
  have he : toggle o s o = !s o := by simp [toggle]
  have hh : toggle o (toggle o s) = s := (toggle o).left_inv s
  cases hs : s o <;> simp [clear,he,hh,hs]

theorem mean_flip (o : Fin n) (G : Event) :
    avg ρ (fun s e t u A ↦ G (toggle o s) e t u A) = avg ρ G :=
  Fintype.expect_equiv (toggle o) _ _ (fun _ ↦ rfl)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
