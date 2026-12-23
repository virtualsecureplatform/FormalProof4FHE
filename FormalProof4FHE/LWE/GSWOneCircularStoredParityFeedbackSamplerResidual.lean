import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinarySearch
import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSamplerBound

/-! # Structured binary kernel search and residual fixed points -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.SamplerResidual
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

/-- Reindex the real draw to the ordinary LWE input for the sampler.
Only the analysis uses the secret to perform this change of variables. -/
def ordinary (x : Sample k) : View k :=
  save (x.2.1 - delta k p x.1,x.2.2 + StoredParity.signal (native k) (publicSamples k) x.1)

noncomputable def weight (x : Sample k) : ℝ :=
  credit (update k p f x) (r (ordinary k p x)) x.1

theorem translate :
    expectation (source k) (weight k p f r) = Eliminate.Sampler.Counting.rate k p f r := by
  simp only [Eliminate.Sampler.Counting.rate,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [weight,Eliminate.Sampler.Counting.event,Equiv.coe_addRight,Basin.translated]
  simp only [ordinary,add_sub_cancel_right,vecMul_add,identity]
  rw [add_right_comm (binaryEmbed s ᵥ* A + _) e,add_assoc _ (-_) _,neg_add_cancel,add_zero]

noncomputable def rate (b d m : ℕ) :=
  expectation (source k) fun x ↦
    if Nonlinear.Remains k p f t b d x ∧ (m : ℝ) * weight k p f r x < 1 then
      reward k f x (actual k x) else 0

variable (F : ∀ j, Guess j)

theorem compare (b d m : ℕ) :
    rate k p (F k) t r b d m ≤ wins k (F k) ∧
    wins k (F k) - rate k p (F k) t r b d m ≤
      (wins k (F k) - Nonlinear.rate k p (F k) t b d) +
        m * Eliminate.Sampler.Counting.rate k p (F k) r := by
  rw [Correction.diagonal,rate,Nonlinear.rate,← translate,← expectation_const_mul]
  constructor
  · apply Span.mono_E
    intro x
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro x
  have hw : 0 ≤ (m : ℝ) * weight k p (F k) r x :=
    mul_nonneg (Nat.cast_nonneg _) (Eliminate.Sampler.positive _ _ _)
  unfold reward
  by_cases h : Nonlinear.Remains k p (F k) t b d x <;> simp only [h,true_and,false_and] <;>
    split_ifs <;> linarith

variable (T B D M C : Polynomial ℕ) (plan : ∀ j, Plan j) (gen : ∀ j, Generator j)
  (hl : Hard dimension) (hs : ∀ j, Small j (gen j) C)
include hl hs

theorem negligible_loss (P : Polynomial ℕ)
    (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (plan j) (F j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j))) := by
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ _ F _ _ _).2)
    (negligible_ofReal_add (Nonlinear.negligible_loss F T B D plan hl P hf) ?_)
  refine negligible_of_le ?_ (negligible_polynomial_mul
    (Eliminate.Sampler.SecurityBound.secure F plan gen P C hl hf hs) M)
  intro j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem binary_iff :
    BinarySearch.Secure ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (rate j (plan j) (G j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j))) := by
  rw [← BinarySearch.oneWay_iff]
  constructor
  · intro h P G hg
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ _ G _ _ _).1)
      (h P G hg)
  intro h P G hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h P G hg)
    (negligible_loss G T B D M C plan gen hl hs P hg))
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith

omit hs hl in
/-- A single recovery family must evade every polynomial sampler and threshold.
The quantifiers allow the sampler to be designed for the particular family. -/
theorem obstruction (failure : ¬Circular) :
    ¬Hard dimension ∨
      (¬BinarySearch.Secure ∧
        ∃ (P : Polynomial ℕ) (G : ∀ j, Guess j),
          (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (P.eval j)) ∧
          ∀ (T B D M C : Polynomial ℕ) (plan : ∀ j, Plan j) (gen : ∀ j, Generator j),
            (∀ j, Small j (gen j) C) →
            ¬negligible (fun j ↦ ENNReal.ofReal
              (rate j (plan j) (G j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j)))) := by
  by_cases hard : Hard dimension
  · right
    refine ⟨fun h ↦ failure ((BinarySearch.circular_iff hard).mpr h),?_⟩
    have hn := mt (circular_iff_oneWay hard).mpr failure
    unfold OneWay at hn
    push Not at hn
    obtain ⟨P,G,hg,bad⟩ := hn
    refine ⟨P,G,hg,?_⟩
    intro T B D M C plan gen small negligible_rate
    apply bad
    refine negligible_of_le ?_ (negligible_ofReal_add negligible_rate
      (negligible_loss G T B D M C plan gen hard small P hg))
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact Or.inl hard

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.SamplerResidual
