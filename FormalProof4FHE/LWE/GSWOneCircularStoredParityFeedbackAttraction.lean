import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackBasin

/-! # Removing successes with inverse-polynomial basins of attraction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Attraction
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

def HitBy (x : Sample k) (a : Secret k) : Prop :=
  ∃ r ≤ t, (update k p f x)^[r] a = x.1

noncomputable def fraction (x : Sample k) : ℝ :=
  𝔼 a, if HitBy k p f t x a then (1:ℝ) else 0

theorem by_time (x : Sample k) (h : f (save (x.2 + actual k x)) = x.1) :
    fraction k p f t x = Basin.mass k p f t x := by
  have he : update k p f x x.1 = x.1 := (Basin.correct k p f x).trans h
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  unfold reaches
  apply if_congr _ rfl rfl
  refine ⟨?_,fun h ↦ ⟨t,le_rfl,h⟩⟩
  rintro ⟨r,hr,ha⟩
  rw [← Nat.sub_add_cancel hr,Function.iterate_add_apply,ha]
  exact Function.iterate_fixed he _

noncomputable def residual (d : ℕ) :=
  expectation (source k) fun x ↦
    if 1 ≤ (d:ℝ) * fraction k p f t x then 0 else reward k f x (actual k x)

variable (F : ∀ j, Guess j)

theorem sandwich (d : ℕ) :
    residual k p (F k) t d ≤ wins k (F k) ∧
    wins k (F k) ≤ residual k p (F k) t d +
      d * expectation (source k) (Basin.mass k p (F k) t) := by
  rw [Correction.diagonal,residual,← expectation_const_mul,← expectation_add]
  constructor
  · apply Span.mono_E
    intro x
    unfold reward
    split_ifs <;> norm_num
  apply Span.mono_E
  intro x
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Basin.nonneg k p (F k) t x)
  by_cases he : F k (save (x.2 + actual k x)) = x.1
  · rw [by_time k p (F k) t x he]
    unfold reward
    rw [ite_eq_left he]
    split <;> linarith
  unfold reward
  rw [ite_eq_right he]
  split <;> linarith

variable (P T D : Polynomial ℕ) (plan : ∀ j, Plan j) (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
include hl hf

theorem cost :
    negligible (fun j ↦ ENNReal.ofReal (((D.eval j : ℕ) : ℝ) *
      expectation (source j) (Basin.mass j (plan j) (F j) (T.eval j)))) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (Basin.small P T F plan hl hf) D)
  intro j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem removed :
    negligible (fun j ↦ ENNReal.ofReal
      (wins j (F j) - residual j (plan j) (F j) (T.eval j) (D.eval j))) := by
  refine negligible_of_le ?_ (cost F P T D plan hl hf)
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr (sandwich j _ _ F _).2)

omit hf in
theorem circular_iff :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (residual j (plan j) (G j) (T.eval j) (D.eval j))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h B G hg
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (sandwich j _ _ G _).1) (h B G hg)
  intro h B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (sandwich j _ _ G _).2)
    (negligible_ofReal_add (h B G hg) (cost G B T D plan hl hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Attraction
