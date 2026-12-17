import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackChain

/-! # Simultaneous residual on the original fresh key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Residual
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


def Remains (b d : ℕ) (x : Sample k) : Prop :=
  ¬BinaryResidual.Forced k b f x ∧ (d:ℝ) * Attraction.fraction k p f t x < 1

noncomputable def rate (b d : ℕ) :=
  expectation (source k) fun x ↦
    if Remains k p f t b d x then reward k f x (actual k x) else 0

theorem outside (b d : ℕ) (x : Sample k) (h : Remains k p f t b d x)
    (he : f (save (x.2 + actual k x)) = x.1) : ¬Chain.Certified k p f t d x := by
  have hz := h.2
  rw [Attraction.by_time k p f t x he] at hz
  exact fun hc ↦ hz.not_ge (Chain.large k p f t x d hc)

variable (F : ∀ j, Guess j)

theorem compare (b d : ℕ) :
    rate k p (F k) t b d ≤ wins k (F k) ∧
    wins k (F k) - rate k p (F k) t b d ≤
      (wins k (F k) - BinaryResidual.residual k b (F k)) +
      (wins k (F k) - Attraction.residual k p (F k) t d) := by
  rw [Correction.diagonal,rate,BinaryResidual.residual,Attraction.residual]
  constructor
  · apply Span.mono_E
    intro x
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro x
  by_cases h : BinaryResidual.Forced k b (F k) x <;>
    by_cases ht : 1 ≤ (d:ℝ) * Attraction.fraction k p (F k) t x <;>
    simp only [Remains,← not_le,h,ht,not_true_eq_false,not_false_eq_true,
      and_true,false_and,ite_true,ite_false] <;> unfold reward <;> split <;> norm_num

variable (T B D : Polynomial ℕ) (plan : ∀ j, Plan j) (hl : Hard dimension)
include hl

theorem negligible_loss (P : Polynomial ℕ)
    (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (plan j) (F j) (T.eval j) (B.eval j) (D.eval j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ F _ _).2)
    (negligible_ofReal_add (BinaryResidual.certified_negligible hl B P F hf)
      (Attraction.removed F P T D plan hl hf))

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

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Residual
