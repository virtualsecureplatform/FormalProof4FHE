import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegree

/-! # Low-degree certificates for correctness under control replacements -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.DegreeBound
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)


open Degree
open BinaryResidual (template)
open BinaryTemplates (Agree)

variable (f : Guess k) (x : Sample k)

def accepts (a : Secret k) : Bool :=
  decide (f (save (x.2 + applyShift k (template k a) x.1)) = x.1)

theorem exact_key :
    accepts k f x x.1 = true ↔ f (save (x.2 + actual k x)) = x.1 := by
  have he : x.2 + actual k x = x.2 + applyShift k (template k x.1) x.1 := by
    refine Prod.ext rfl ?_
    funext j
    apply BinaryResidual.agreement k x Finset.univ x.1 (fun _ _ ↦ rfl)
    unfold Security.count at j
    refine Fin.addCases (fun i ↦ Or.inl (public_untouched k i))
      (fun l ↦ Or.inr ⟨l,rfl,Or.inl (Finset.mem_univ _)⟩) j
  rw [he,accepts,decide_eq_true_eq]

theorem forced {b : ℕ} (h : BinaryResidual.Forced k b f x) :
    Certificate b (accepts k f x) := by
  obtain ⟨T,ht,he⟩ := h
  refine ⟨T.card,_,ht,subcube x.1 T,⟨x.1,decide_eq_true (show Agree x.1 T x.1 from
    fun _ _ ↦ rfl)⟩,?_⟩
  intro a ha
  exact decide_eq_true (he _ rfl (BinaryResidual.agreement k x T a (of_decide_eq_true ha)))

theorem average :
    expectation (source k) (fun y ↦ Degree.mass (accepts k f y)) =
      𝔼 a, expectation (source k) (fun y ↦ response k f y (template k a)) := by
  simp only [Degree.mass,expectation,← Finset.mul_expect,Finset.expect_sum_comm,
    accepts,Degree.bit,decide_eq_true_eq,response,reward]

variable (F : ∀ j, Guess j) (hl : Hard dimension) (P : Polynomial ℕ)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))

include hl hf in
theorem secure :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (fun y ↦ Degree.mass (accepts j (F j) y)))) := by
  obtain ⟨ε,he,hu⟩ := uniform_affine F hl hf
  refine negligible_of_le ?_ he
  intro j
  rw [average]
  exact ENNReal.ofReal_le_ofReal (Finset.expect_le Finset.univ_nonempty (fun a _ ↦ hu j _))

def Rare (b : ℕ) : Prop := (b:ℝ) * Degree.mass (accepts k f x) < 1

theorem excluded {b : ℕ} (hr : Rare k f x b) : ¬Certificate b (accepts k f x) :=
  fun h ↦ not_lt_of_ge (Degree.lower _ _ h) hr

theorem high {b d : ℕ} (hd : 2^d ≤ b) (hr : Rare k f x b)
    (hw : f (save (x.2 + actual k x)) = x.1) : ¬Low d (accepts k f x) := by
  intro h
  exact excluded k f x hr ⟨d,_,hd,h,⟨x.1,(exact_key k f x).mpr hw⟩,fun _ ↦ id⟩

open Eliminate.Sampler.Gates (Generator Small)

variable (p : Plan k) (t : ℕ) (r : Generator k)

def Remains (b d m : ℕ) : Prop :=
  Nonlinear.Remains k p f t b d x ∧ (m:ℝ) * SamplerResidual.weight k p f r x < 1

noncomputable def rate (b d m : ℕ) :=
  expectation (source k) fun y ↦
    if Remains k f y p t r b d m ∧ Rare k f y d then
      reward k f y (actual k y) else 0

theorem compare (b d m : ℕ) :
    rate k (F k) p t r b d m ≤ wins k (F k) ∧
    wins k (F k) - rate k (F k) p t r b d m ≤
      (wins k (F k) - SamplerResidual.rate k p (F k) t r b d m) +
        d * expectation (source k) (fun y ↦ Degree.mass (accepts k (F k) y)) := by
  rw [Correction.diagonal,rate,SamplerResidual.rate,← expectation_const_mul]
  constructor
  · apply Span.mono_E
    intro y
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro y
  have hw : 0 ≤ (d:ℝ) * Degree.mass (accepts k (F k) y) := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg fun a _ ↦ ?_)
    unfold Degree.bit
    split <;> norm_num
  unfold reward Remains Rare
  by_cases h : Nonlinear.Remains k p (F k) t b d y ∧ (m:ℝ) * SamplerResidual.weight k p (F k) r y < 1 <;>
    simp only [h,true_and,false_and] <;> split_ifs <;> linarith

variable (T B D M C : Polynomial ℕ) (plan : ∀ j, Plan j) (gen : ∀ j, Generator j)
  (hs : ∀ j, Small j (gen j) C)

include hl hf hs in
theorem negligible_loss :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (F j) (plan j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j))) := by
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ _ _ _ _ _).2)
    (negligible_ofReal_add (SamplerResidual.negligible_loss F T B D M C plan gen hl hs P hf) ?_)
  refine negligible_of_le ?_ (negligible_polynomial_mul (secure F hl P hf) D)
  intro j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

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
              (rate j (G j) (plan j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j)))) := by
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
      (negligible_loss G hard P hg T B D M C plan gen small))
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact Or.inl hard


include hl in
/-- It suffices to bound the probability of genuine recovery without
a low-degree minorant. The polynomial may depend on the recovery family. -/
theorem circular_iff :
    Circular ↔ ∀ (A : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (A.eval j)) →
      ∃ Q : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal (expectation (source j)
        (fun y ↦ if Certificate (Q.eval j) (accepts j (G j) y) then 0
          else reward j (G j) y (actual j y)))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h A G hg
    refine ⟨1,negligible_of_le ?_ (h A G hg)⟩
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [Correction.diagonal]
    apply Span.mono_E
    intro y
    unfold reward
    split_ifs <;> norm_num
  intro h A G hg
  obtain ⟨Q,hq⟩ := h A G hg
  have hs : negligible (fun j ↦ ENNReal.ofReal
      (((Q.eval j : ℕ) : ℝ) * expectation (source j) (fun y ↦ Degree.mass (accepts j (G j) y)))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (secure G hl A hg) Q)
    intro j
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine negligible_of_le ?_ (negligible_ofReal_add hq hs)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Correction.diagonal,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro y
  split
  next hc =>
    rw [zero_add]
    refine le_trans ?_ (Degree.lower _ _ hc)
    unfold reward
    split <;> norm_num
  refine le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (Finset.expect_nonneg fun a _ ↦ ?_))
  unfold Degree.bit
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.DegreeBound
