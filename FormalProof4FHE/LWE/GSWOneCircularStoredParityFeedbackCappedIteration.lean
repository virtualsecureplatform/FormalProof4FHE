import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCappedBound

/-! # Nonuniform candidate samplers and the sizes of all fixed-point basins -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.CappedIteration
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)

open Feedback.Basin (update)
open Eliminate.Sampler
open Eliminate.Sampler.Gates (Generator Small)

variable (p : Plan k) (f : Guess k) (t : ℕ) (r : Generator k)


open Feedback.SamplerResidual (ordinary)
open Eliminate (roots)

noncomputable def weight (x : Sample k) :=
  let R := r (ordinary k p x)
  Capped.mass (update k p f x) R (prob R x.1)

theorem translate :
    expectation (source k) (weight k p f r) =
      Capped.rate k p f r (Eliminate.Sampler.Counting.draw k r) := by
  simp only [Capped.rate,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [weight,Capped.event,Eliminate.Sampler.Counting.draw,Equiv.coe_addRight,Basin.translated]
  simp only [ordinary,add_sub_cancel_right,vecMul_add,identity]
  rw [add_right_comm (binaryEmbed s ᵥ* A + _) e,add_assoc _ (-_) _,neg_add_cancel,add_zero]

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (P : Polynomial ℕ)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))

include hl hf in
theorem secure (gen : ∀ j, Generator j) (B : Polynomial ℕ) (hr : ∀ j, Small j (gen j) B) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (weight j (plan j) (F j) (gen j)))) := by
  simp_rw [translate]
  exact Capped.secure F plan gen P B hl hf hr
    (fun j ↦ Eliminate.Sampler.Counting.draw j (gen j))
    (fun _ _ ↦ nn _ _) (Eliminate.Sampler.SecurityBound.solve_small gen B hl hr)

def iterate : Generator k := fun v ↦ (step k p f v)^[t]

noncomputable def basin (x : Sample k) (y : Secret k) :=
  prob ((update k p f x)^[t]) y

theorem at_secret (x : Sample k) :
    basin k p f t x x.1 = Basin.mass k p f t x := rfl

noncomputable def share (x : Sample k) :=
  ∑ y ∈ roots (update k p f x), min (basin k p f t x y) (basin k p f t x x.1)

theorem identity (x : Sample k) :
    share k p f t x = weight k p f (iterate k p f t) x := by
  have he : step k p f (ordinary k p x) = update k p f x := by
    funext a
    simp only [ordinary,step,query,unpack,readView_storeTranscript,update]
    rw [sub_add_eq_add_sub]
  simp only [weight,iterate,he]
  rfl

theorem dominates (x : Sample k) (hw : f (save (x.2 + actual k x)) = x.1) :
    Attraction.fraction k p f t x ≤ share k p f t x := by
  rw [Attraction.by_time k p f t x hw,← at_secret]
  exact Capped.secret (update k p f x) _ x.1 ((Basin.correct k p f x).trans hw)

theorem partition (x : Sample k) :
    share k p f t x =
      (∑ y ∈ (roots (update k p f x)).filter
        (fun y ↦ basin k p f t x y ≤ basin k p f t x x.1), basin k p f t x y) +
      (((roots (update k p f x)).filter
        (fun y ↦ ¬basin k p f t x y ≤ basin k p f t x x.1)).card : ℝ) *
          basin k p f t x x.1 :=
  Capped.partition _ _ _

include hl hf in
theorem small (T : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (share j (plan j) (F j) (T.eval j)))) := by
  simp_rw [show ∀ j, share j (plan j) (F j) (T.eval j) =
      weight j (plan j) (F j) (iterate j (plan j) (F j) (T.eval j)) from fun j ↦
        funext (identity j _ _ _)]
  apply secure F plan P hl hf _ (Feedback.Gates.budget P T)
  intro j a l
  rw [Feedback.Gates.eval]
  exact Feedback.Gates.output j _ _ (hf j) _ _ l

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.CappedIteration
