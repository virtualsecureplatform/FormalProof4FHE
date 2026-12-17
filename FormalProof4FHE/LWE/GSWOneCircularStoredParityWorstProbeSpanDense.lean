import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanSparse

/-! # Remaining recoveries require dense third differences -/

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

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

noncomputable def denseWins := expectation (source k) fun x ↦
  if successful k p f x ∧ ¬sparse (Basin.update k p f x) (quadraticDim k) then (1:ℝ) else 0

variable (F : ∀ i, Guess i)

theorem partition :
    wins k (F k) = sparseWins k p (F k) + denseWins k p (F k) := by
  rw [Correction.diagonal F k,sparseWins,denseWins,← expectation_add]
  apply congrArg (expectation _)
  funext x
  unfold thin successful reward
  rw [Basin.correct]
  by_cases h : sparse (Basin.update k p (F k) x) (quadraticDim k) <;> simp [h]

theorem circular_iff_dense (hl : Hard quadraticDim) (plan : ∀ i, Plan i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, Guess i),
      (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i v j} (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (denseWins i (plan i) (G i))) := by
  have hn : Hard dimension :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise quadratic_fits
      (fun _ ↦ le_rfl) hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h P G hg
    refine negligible_of_le ?_ (h P G hg)
    intro i
    apply ENNReal.ofReal_le_ofReal
    rw [partition i (plan i) G]
    apply le_add_of_nonneg_left
    unfold sparseWins expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by unfold thin; split <;> norm_num)
  intro h P G hg
  refine negligible_of_le ?_ (negligible_ofReal_add (sparse_secure hl G plan P hg) (h P G hg))
  intro i
  exact le_of_eq (congrArg ENNReal.ofReal (partition i (plan i) G))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
