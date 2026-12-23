import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackOutput

/-! # Binary LWE security for low-degree deviations with few values -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.OutputBound
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)

open Eliminate.Output
open Eliminate.Sampler.Gates (Generator Small)
open Feedback.Basin (update)

variable (p : Plan k) (f : Guess k)


noncomputable def explained (b : ℕ) (x : Sample k) :=
  if Few (update k p f x) b then reward k f x (actual k x) else 0

theorem subset (b : ℕ) (x : Sample k) :
    explained k p f b x ≤ InterpolationBound.explained k p f b x := by
  unfold explained InterpolationBound.explained reward
  split
  next h =>
    by_cases hw : f (save (x.2 + actual k x)) = x.1
    · have hc := Eliminate.Output.covered _ h x.1 ((Basin.correct k p f x).trans hw)
      rw [ite_eq_left (Or.inr hc)]
    simp [hw]
  split_ifs <;> norm_num

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (hl : Hard dimension) (P : Polynomial ℕ)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))



include hl hf in
theorem secure (B : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (explained j (plan j) (F j) (B.eval j)))) := by
  refine negligible_of_le ?_ (InterpolationBound.nonlinear_success F plan hl P hf B)
  intro j
  exact ENNReal.ofReal_le_ofReal (Span.mono_E _ (subset j _ _ _))

/-- On the remaining successful draws, every degree bound on the response
forces a lower bound on the number of different interpolation errors. -/
theorem many (x : Sample k) {b d r : ℕ} (hb : 2^((d+1)*r) ≤ b)
    (hs : InterpolationBound.Sparse k p f b x)
    (hw : f (save (x.2 + actual k x)) = x.1)
    (hg : ∀ i, Degree.Low (d+1) (fun a ↦ update k p f x a i)) :
    2^r < (Finset.univ.image (deviation (update k p f x))).card := by
  by_contra! hc
  have h : Few (update k p f x) b := ⟨d+1,r,hb,hc,Eliminate.Output.degree _ hg⟩
  exact (InterpolationBound.outside k p f x hs hw).2
    (Eliminate.Output.covered _ h x.1 ((Basin.correct k p f x).trans hw))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.OutputBound
