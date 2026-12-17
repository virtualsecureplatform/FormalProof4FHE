import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackFlat

/-! # Only nonlinear response maps remain in the original game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Nonlinear
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)


open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)
open Feedback.Gates (run)

variable (p : Plan k) (f : Guess k) (t : ℕ)


open Feedback.Basin (update reaches mass)


open BinaryTemplates (Agree)



open Eliminate (Flat)

noncomputable def linearPart (x : Sample k) : ℝ :=
  if Flat (update k p f x) ∧ update k p f x x.1 = x.1 then 1 else 0

theorem translate :
    expectation (source k) (linearPart k p f) = Eliminate.Counting.rate k p f := by
  simp only [Eliminate.Counting.rate,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [linearPart,Eliminate.Counting.event,Equiv.coe_addRight,Basin.translated]

def Remains (b d : ℕ) (x : Sample k) : Prop :=
  Residual.Remains k p f t b d x ∧ ¬Flat (update k p f x)

noncomputable def rate (b d : ℕ) :=
  expectation (source k) fun x ↦
    if Remains k p f t b d x then reward k f x (actual k x) else 0

variable (F : ∀ j, Guess j)

theorem compare (b d : ℕ) :
    rate k p (F k) t b d ≤ wins k (F k) ∧
    wins k (F k) - rate k p (F k) t b d ≤
      (wins k (F k) - Residual.rate k p (F k) t b d) + Eliminate.Counting.rate k p (F k) := by
  rw [Correction.diagonal,rate,Residual.rate,← translate]
  constructor
  · apply Span.mono_E
    intro x
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro x
  unfold Remains reward linearPart
  rw [Basin.correct]
  split_ifs <;> norm_num
  tauto

variable (T B D : Polynomial ℕ) (plan : ∀ j, Plan j) (hl : Hard dimension)
include hl

theorem affine_success (P : Polynomial ℕ)
    (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (linearPart j (plan j) (F j)))) := by
  simp_rw [translate]
  exact Eliminate.SecurityBound.secure F plan P hl hf

theorem negligible_loss (P : Polynomial ℕ)
    (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (plan j) (F j) (T.eval j) (B.eval j) (D.eval j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ F _ _).2)
    (negligible_ofReal_add (Residual.negligible_loss F T B D plan hl P hf)
      (Eliminate.SecurityBound.secure F plan P hl hf))
theorem circular_iff :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (rate j (plan j) (G j) (T.eval j) (B.eval j) (D.eval j))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h P G hg
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ G _ _).1)
      (h P G hg)
  intro h P G hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h P G hg)
    (negligible_loss G T B D plan hl P hg))
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Nonlinear
