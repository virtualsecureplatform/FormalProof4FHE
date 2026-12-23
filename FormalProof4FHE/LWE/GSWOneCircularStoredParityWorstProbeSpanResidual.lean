import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanSecurity

/-! # Low-degree responses on genuine draws and the surviving successes -/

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

open Filter

noncomputable def lowWins := expectation (source k) fun x ↦
  if successful k p f x ∧ simple k e p f d x then (1:ℝ) else 0

noncomputable def outside := expectation (source k) fun x ↦
  if successful k p f x ∧ captured k e p f d x = false then (1:ℝ) else 0

theorem low_le : lowWins k e p f d ≤ rate k e p f d := by
  apply Span.mono_E
  intro x
  split
  next h => simp [captures k e p f d x h.1 h.2]
  split <;> norm_num

variable (F : ∀ i, Guess i)

theorem compare :
    outside k e p (F k) d ≤ wins k (F k) ∧
    wins k (F k) ≤ outside k e p (F k) d + rate k e p (F k) d := by
  have hw : wins k (F k) = expectation (source k) fun x ↦
      if successful k p (F k) x then (1:ℝ) else 0 := by
    rw [Correction.diagonal F k]
    apply congrArg (expectation _)
    funext x
    unfold successful reward
    rw [Basin.correct]
    congr 1
  rw [hw,outside,rate,← expectation_add]
  constructor
  · apply Span.mono_E
    intro x
    by_cases h : successful k p (F k) x <;> simp [h]
    split <;> norm_num
  apply Span.mono_E
  intro x
  cases h : captured k e p (F k) d x <;> simp
  split <;> norm_num

variable {dim deg : ℕ → ℕ} (hl : Hard dim) (hsize : ∀ᶠ i in atTop, room (dim i) (deg i) i)
  (E : ∀ i, Order (dim i) i) (plan : ∀ i, Plan i)
  (P : Polynomial ℕ)
  (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i))

include hl hsize hf in
theorem low_secure :
    negligible (fun i ↦ ENNReal.ofReal (lowWins i (E i) (plan i) (F i) (deg i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (low_le i _ _ _ _))
    (span_secure hl hsize E plan P F hf)

include hl hsize in
theorem circular_iff_outside :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, Guess i),
      (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i v j} (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (outside i (E i) (plan i) (G i) (deg i))) := by
  have hd (i : ℕ) : dim i ≤ dimension i := by
    have h := Fintype.card_congr (E i)
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have hn : Hard dimension :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise hd (fun _ ↦ le_rfl) hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h Q G hg
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (compare i (E i) (plan i) (deg i) G).1) (h Q G hg)
  intro h Q G hg
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (compare i (E i) (plan i) (deg i) G).2)
    (negligible_ofReal_add (h Q G hg) (span_secure hl hsize E plan Q G hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
