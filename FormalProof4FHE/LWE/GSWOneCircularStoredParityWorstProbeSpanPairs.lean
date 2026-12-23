import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanLoss

/-! # Computable tests from paired decompositions of the diagonal -/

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

variable {t : ℕ} (A : View k → Fin t → Square (dimension k))

noncomputable def rankParity (v : V) := sweep (fun i ↦ full (A v i))

theorem rank_build (P T₀ : Polynomial ℕ) (ht : t = T₀.eval k)
    (ha : ∀ l i o, Builds S {fun v ↦ A v l i o} (P.eval k)) :
    Builds S {rankParity k A} ((parityCost P T₀).eval k) := by
  have hn : 0 < N := by rw [dim_eq]; unfold scale; positivity
  exact read_build k (fun v _ ↦ A v) P T₀ ht (fun _ ↦ ha) ⟨0,hn⟩

def decomposes (v : V) :=
  ∃ (b : Fin t → Secret k) (h : Secret k → Bool), paired k h ∧
    ∀ a, diagonalBit k f v a = (h a ^^ sweep (fun l ↦ decide (encode (A v l) a = b l)))

theorem rank_eq (v : V) (h : decomposes k f A v) : oddBit k f v = rankParity k A v := by
  obtain ⟨b,g,⟨τ,hi,hn,he⟩,ha⟩ := h
  unfold oddBit rankParity
  rw [funext ha]
  rw [sweep_plus,sweep_cancel g τ hi hn he,Bool.false_xor]
  rw [sweep_exchange (fun a l ↦ decide (encode (A v l) a = b l))]
  simp_rw [sweep_fiber]

noncomputable def unpaired (v : V) := decide (¬decomposes k f A v)

theorem pair_loss : loss k f (rankParity k A) ≤
    live k (unpaired k f A) + flat k (unpaired k f A) := by
  have h (v : V) (h₁ : oddBit k f v ≠ rankParity k A v) : unpaired k f A v = true :=
    decide_eq_true fun hd ↦ h₁ (rank_eq k f A v hd)
  have hb (a b c : Bool) (he : a ≠ b → c = true) :
      (if a && !b then (1:ℝ) else 0) ≤ if c then 1 else 0 := by
    cases a <;> cases b <;> cases c <;> simp_all
  apply add_le_add
  · apply Span.mono_E
    intro x
    exact hb _ _ _ (h _)
  · apply Finset.expect_le_expect
    intro x _
    exact hb _ _ _ (fun ht ↦ h _ (Ne.symm ht))

theorem circular_of_pairs (hl : Hard dimension)
    (h : ∀ (P : Polynomial ℕ) (F : ∀ i, Guess i),
      (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) →
      ∃ (T₀ Q : Polynomial ℕ) (G : ∀ i, View i → Fin (T₀.eval i) → Square (dimension i)),
        (∀ i l u o, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i v l u o} (Q.eval i)) ∧
        negligible (fun i ↦ ENNReal.ofReal (live i (unpaired i (F i) (G i)) +
          flat i (unpaired i (F i) (G i))))) : Circular := by
  apply (circular_iff_readable hl).mpr
  intro P F hf
  obtain ⟨T₀,Q,G,hg,hn⟩ := h P F hf
  refine ⟨parityCost Q T₀,fun i ↦ rankParity i (G i),
    fun i ↦ rank_build i (G i) Q T₀ rfl (hg i),?_⟩
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (pair_loss i (F i) (G i))) hn

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
