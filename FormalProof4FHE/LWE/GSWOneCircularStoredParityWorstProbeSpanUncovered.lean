import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanVisibility

/-! # Residual recovery after testing output parities -/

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

open Restriction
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

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))
open Filter

variable (E : ∀ i, Order (quadraticDim i) i) (plan : ∀ i, Plan i)
  (A : Polynomial ℕ)

theorem exterior_room : ∀ᶠ i in atTop, i ≤ dimension i - quadraticDim i := by
  filter_upwards [quarter_room] with i hi
  unfold slots at hi
  omega

noncomputable def economicalWins (a s : ℕ) := expectation (source k) fun x ↦
  if successful k p f x ∧ economical k e p f a s x then (1:ℝ) else 0

theorem economical_secure (hl : Hard quadraticDim) (P : Polynomial ℕ) (F : ∀ i, Guess i)
    (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (economicalWins i (E i) (plan i) (F i) (A.eval i) (dimension i / 4))) := by
  refine negligible_of_eventuallyLE ?_ (coverage_secure hl exterior_room E plan P A F hf)
  filter_upwards [quarter_room] with i hi
  apply ENNReal.ofReal_le_ofReal
  unfold economicalWins coverage
  apply Span.mono_E
  intro x
  split
  · rename_i h
    rw [ite_eq_left (economical_covered i _ _ _ _ _ hi x h.1 h.2)]
  split <;> norm_num

noncomputable def uncoveredWins (b : Order (quadraticDim k) k) (a : ℕ) :=
  expectation (source k) fun x ↦
    if (successful k p f x ∧ ¬sparse (Basin.update k p f x) (quadraticDim k)) ∧
      ¬covered k b p f a x then (1:ℝ) else 0

theorem uncovered_compare (b : Order (quadraticDim k) k) (a : ℕ) :
    uncoveredWins k p f b a ≤ denseWins k p f ∧
    denseWins k p f ≤ uncoveredWins k p f b a + coverage k b p f a := by
  unfold uncoveredWins denseWins coverage
  rw [← expectation_add]
  constructor <;> apply Span.mono_E <;> intro x <;>
    by_cases h : covered k b p f a x <;> simp [h] <;> split <;> norm_num

theorem circular_iff_uncovered (hl : Hard quadraticDim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, Guess i),
      (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i v j} (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal
        (uncoveredWins i (plan i) (G i) (E i) (A.eval i))) := by
  rw [circular_iff_dense hl plan]
  constructor
  · intro h Q G hg
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (uncovered_compare i _ _ (E i) (A.eval i)).1) (h Q G hg)
  intro h Q G hg
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (uncovered_compare i _ _ (E i) (A.eval i)).2)
    (negligible_ofReal_add (h Q G hg) (coverage_secure hl exterior_room E plan Q A G hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
