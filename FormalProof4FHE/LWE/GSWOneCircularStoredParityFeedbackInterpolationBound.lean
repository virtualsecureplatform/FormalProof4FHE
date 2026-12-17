import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackInterpolationLocal

/-! # Binary LWE bounds nonlinear feedback via affine interpolation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.InterpolationBound
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)



open Eliminate.Interpolation
open Eliminate.Sampler.Gates (Generator Small)
open Feedback.Basin (update)

variable (p : Plan k) (f : Guess k)

noncomputable def weight (x : Sample k) := Eliminate.Interpolation.average (update k p f x) x.1

theorem translate :
    expectation (source k) (weight k p f) =
      𝔼 a, Eliminate.Sampler.Counting.rate k p f (Cost.generator k p f a) := by
  simp_rw [← SamplerResidual.translate]
  simp only [weight,Eliminate.Interpolation.average,expectation,← Finset.mul_expect,Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he : step k p f (SamplerResidual.ordinary k p x) = update k p f x := by
    funext a
    simp only [SamplerResidual.ordinary,step,query,unpack,readView_storeTranscript,update]
    rw [sub_add_eq_add_sub]
  simp only [SamplerResidual.weight,Cost.generator,he]

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (hl : Hard dimension) (P : Polynomial ℕ)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))

include hl hf in
theorem secure :
    negligible (fun j ↦ ENNReal.ofReal (expectation (source j) (weight j (plan j) (F j)))) := by
  let score := fun j a ↦ Eliminate.Sampler.Counting.rate j (plan j) (F j)
    (Cost.generator j (plan j) (F j) a)
  choose a _ha ha using fun j ↦ Finset.exists_max_image Finset.univ (score j) Finset.univ_nonempty
  refine negligible_of_le ?_ (Eliminate.Sampler.SecurityBound.secure F plan
    (fun j ↦ Cost.generator j (plan j) (F j) (a j)) P (Cost.budget P) hl hf
    (fun j ↦ Cost.small j _ _ (hf j) _))
  intro j
  rw [translate]
  exact ENNReal.ofReal_le_ofReal (Finset.expect_le Finset.univ_nonempty (ha j))

def Sparse (d : ℕ) (x : Sample k) : Prop :=
  ((d:ℝ) * d) * weight k p f x < 1

theorem outside {d : ℕ} (x : Sample k) (h : Sparse k p f d x)
    (hw : f (save (x.2 + actual k x)) = x.1) :
    ¬Local (update k p f x) d ∧ ¬Covered (update k p f x) d x.1 := by
  have hs := (Basin.correct k p f x).trans hw
  exact ⟨fun hc ↦ not_lt_of_ge (local_bound _ _ hs d hc) h,
    fun hc ↦ not_lt_of_ge (covered _ _ hs d hc) h⟩

variable (t : ℕ) (r : Generator k)

noncomputable def rate (b d m : ℕ) :=
  expectation (source k) fun y ↦
    if (DegreeBound.Remains k f y p t r b d m ∧ DegreeBound.Rare k f y d) ∧
        Sparse k p f d y then reward k f y (actual k y) else 0

theorem compare (b d m : ℕ) :
    rate k p (F k) t r b d m ≤ wins k (F k) ∧
    wins k (F k) - rate k p (F k) t r b d m ≤
      (wins k (F k) - DegreeBound.rate k (F k) p t r b d m) +
        ((d:ℝ) * d) * expectation (source k) (weight k p (F k)) := by
  rw [Correction.diagonal,rate,DegreeBound.rate,← expectation_const_mul]
  constructor
  · apply Span.mono_E
    intro y
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro y
  have hw : 0 ≤ ((d:ℝ) * d) * weight k p (F k) y :=
    mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ ↦ Eliminate.Sampler.positive _ _ _)
  unfold reward Sparse
  by_cases h : DegreeBound.Remains k (F k) y p t r b d m ∧ DegreeBound.Rare k (F k) y d <;>
    simp only [h,true_and,false_and] <;> split_ifs <;> linarith

variable (T B D M C : Polynomial ℕ) (gen : ∀ j, Generator j)
  (hs : ∀ j, Small j (gen j) C)

include hl hf hs in
theorem negligible_loss :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (plan j) (F j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j))) := by
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ _ _ _ _ _).2)
    (negligible_ofReal_add (DegreeBound.negligible_loss F hl P hf T B D M C plan gen hs) ?_)
  refine negligible_of_le ?_ (negligible_polynomial_mul (secure F plan hl P hf) (D*D))
  intro j
  rw [Polynomial.eval_mul,ENNReal.ofReal_mul (by positivity),← Nat.cast_mul,ENNReal.ofReal_natCast]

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
      (negligible_loss G plan hard P hg T B D M C gen small))
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact Or.inl hard
noncomputable def explained (d : ℕ) (x : Sample k) : ℝ :=
  if Local (update k p f x) d ∨ Covered (update k p f x) d x.1 then
    reward k f x (actual k x) else 0

include hl hf in
theorem nonlinear_success :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (explained j (plan j) (F j) (D.eval j)))) := by
  have he : negligible (fun j ↦ ENNReal.ofReal
      ((((D.eval j : ℕ) : ℝ) * ((D.eval j : ℕ) : ℝ)) *
        expectation (source j) (weight j (plan j) (F j)))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (secure F plan hl P hf) (D*D))
    intro j
    rw [Polynomial.eval_mul,ENNReal.ofReal_mul (by positivity),← Nat.cast_mul,ENNReal.ofReal_natCast]
  refine negligible_of_le ?_ he
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro y
  have hw : 0 ≤ weight j (plan j) (F j) y :=
    Finset.expect_nonneg fun _ _ ↦ Eliminate.Sampler.positive _ _ _
  unfold explained reward
  split_ifs with hc hy
  · by_contra! h
    exact hc.elim (outside j _ _ y h hy).1 (outside j _ _ y h hy).2
  · exact mul_nonneg (by positivity) hw
  · exact mul_nonneg (by positivity) hw

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.InterpolationBound
