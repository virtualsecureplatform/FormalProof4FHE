import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanMixed

/-! # Residual after both the coverage and generator tests -/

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

variable {ι : Type} [Fintype ι] (layouts : ι → Order r k) (plans : ι → Plan k)
  (g : Helpers k)

noncomputable def remaining (a b : ℕ) := expectation (source k) fun x ↦
  if ((successful k p f x ∧ ¬sparse (Basin.update k p f x) (quadraticDim k)) ∧
    (b:ℝ) * fraction k f layouts plans a x < 1) ∧
    ¬(invariant k p g x ∧ few (Basin.update k p f x) (basis k p g x) (quadraticDim k))
  then (1:ℝ) else 0

theorem remaining_bounds (a b : ℕ) :
    remaining k p f layouts plans g a b ≤ rareWins k p f layouts plans a b ∧
    rareWins k p f layouts plans a b ≤
      remaining k p f layouts plans g a b + mixedWins k p f g := by
  unfold remaining rareWins mixedWins mixedScore
  rw [← expectation_add]
  constructor <;> apply Span.mono_E <;> intro x
  · split
    next h => rw [ite_eq_left h.1]
    split <;> norm_num
  split
  next h =>
    by_cases hu : invariant k p g x ∧ few (Basin.update k p f x) (basis k p g x) (quadraticDim k)
    · rw [ite_eq_left (And.intro ⟨h.1.1,hu.1⟩ hu.2)]
      apply le_add_of_nonneg_left
      split <;> norm_num
    rw [ite_eq_left (And.intro h hu)]
    apply le_add_of_nonneg_right
    split <;> norm_num
  split <;> split <;> norm_num

variable {ιs : ℕ → Type} [∀ i, Fintype (ιs i)] [∀ i, Nonempty (ιs i)]
  (E : ∀ i, ιs i → Order (quadraticDim i) i) (U : ∀ i, ιs i → Plan i)
  (plan : ∀ i, Plan i) (A T₀ : Polynomial ℕ)

theorem circular_iff_remaining (hl : Hard quadraticDim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ i, Guess i),
      (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) →
      ∃ (Q : Polynomial ℕ) (G : ∀ i, Helpers i),
        (∀ i l j, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i l v j} (Q.eval i)) ∧
        negligible (fun i ↦ ENNReal.ofReal
          (remaining i (plan i) (F i) (E i) (U i) (G i) (A.eval i) (T₀.eval i))) := by
  rw [circular_iff_rare E U plan A T₀ hl]
  constructor
  · intro h P F hf
    refine ⟨P,fun i _ ↦ F i,fun i _ ↦ hf i,?_⟩
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (remaining_bounds i _ _ (E i) (U i) _ (A.eval i) (T₀.eval i)).1) (h P F hf)
  intro h P F hf
  obtain ⟨Q,G,hg,hn⟩ := h P F hf
  have hm := mixed_secure hl plan (P+Q) F G
    (fun i j ↦ (hf i j).budget (by rw [Polynomial.eval_add]; omega))
    (fun i l j ↦ (hg i l j).budget (by rw [Polynomial.eval_add]; omega))
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (remaining_bounds i _ _ (E i) (U i) (G i) (A.eval i) (T₀.eval i)).2)
    (negligible_ofReal_add hn hm)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
