import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackParityGates

/-! # Unknown affine summaries of nonlinear feedback under binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.ParityBound
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)



open Eliminate.ParitySpace
open Eliminate.Sampler.Gates (Generator Small)
open Feedback.Basin (update)

variable (p : Plan k) (f : Guess k)


def depth (b : ℕ) := Nat.log 2 (b+1) + 1

theorem bounds (b : ℕ) : b ≤ 2^depth b ∧ 2^depth b ≤ (b+1)*2 := by
  constructor
  · exact (Nat.le_succ b).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  rw [depth,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero b))

noncomputable def rewardPart (b : ℕ) (x : Sample k) :=
  if SmallImage (update k p f x) b then reward k f x (actual k x) else 0

noncomputable def amount (x : Sample k) (D : Finset (Secret k)) :=
  Eliminate.ParitySpace.total (update k p f x) D x.1

theorem point (b : ℕ) (x : Sample k) :
    rewardPart k p f b x ≤ ((2:ℝ)^depth b * 2^depth b) * trial (depth b) (amount k p f x) := by
  have hn : 0 ≤ trial (depth b) (amount k p f x) := by
    rw [← Eliminate.ParitySpace.const (n := N) (depth b) 0]
    exact Eliminate.ParitySpace.mono _ (fun _ _ _ ↦ Eliminate.ParitySpace.positive _ _ _)
  unfold rewardPart reward
  split_ifs with hc hy
  · obtain ⟨U,hu,hm,hf⟩ := hc
    exact Eliminate.ParitySpace.expected _ _ ((Basin.correct k p f x).trans hy) _
      ⟨U,hu,hm.trans (bounds b).1,hf⟩
  · exact mul_nonneg (by positivity) hn
  · exact mul_nonneg (by positivity) hn

theorem swap (d : ℕ) (H : Sample k → Finset (Secret k) → ℝ) :
    expectation (source k) (fun x ↦ trial d (H x)) =
      trial d (fun D ↦ expectation (source k) (fun x ↦ H x D)) := by
  induction d generalizing H with
  | zero => rfl
  | succ d ih =>
    simp only [trial]
    rw [ih (fun x D ↦ 𝔼 z, H x (extend D z))]
    simp only [expectation,← Finset.mul_expect,Finset.expect_sum_comm]

noncomputable def score (D : Finset (Secret k)) (a : Secret k) :=
  Eliminate.Sampler.Counting.rate k p f (Cost.generator k p f D a)

theorem translate (D : Finset (Secret k)) :
    expectation (source k) (fun x ↦ amount k p f x D) = ∑ a ∈ D, score k p f D a := by
  simp only [score,← SamplerResidual.translate,amount,Eliminate.ParitySpace.total,expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have he : step k p f (SamplerResidual.ordinary k p x) = update k p f x := by
    funext a
    simp only [SamplerResidual.ordinary,step,query,unpack,readView_storeTranscript,update]
    rw [sub_add_eq_add_sub]
  simp only [SamplerResidual.weight,Cost.generator,he]

theorem finite (b : ℕ) :
    ∃ (D : Finset (Secret k)) (a : Secret k), D.card ≤ (b+1)*2 ∧
      expectation (source k) (rewardPart k p f b) ≤
        ((((b+1)*2 : ℕ) : ℝ)^3) * score k p f D a := by
  let c := (b+1)*2
  let U := (Finset.univ : Finset (Finset (Secret k) × Secret k)).filter fun t ↦ t.1.card ≤ c
  have hne : U.Nonempty := ⟨(∅,Eliminate.origin N),by simp [U]⟩
  obtain ⟨⟨D,a⟩,ht,hmax⟩ := Finset.exists_max_image U (fun t ↦ score k p f t.1 t.2) hne
  refine ⟨D,a,(Finset.mem_filter.mp ht).2,?_⟩
  have hn : 0 ≤ score k p f D a := by
    unfold score Eliminate.Sampler.Counting.rate expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Eliminate.Sampler.positive _ _ _)
  refine (Span.mono_E (source k) (point k p f b)).trans ?_
  rw [expectation_const_mul,swap]
  have hu : trial (depth b) (fun E ↦ expectation (source k) (fun x ↦ amount k p f x E)) ≤
      (c:ℝ) * score k p f D a := by
    rw [← Eliminate.ParitySpace.const (n := N) (depth b) ((c:ℝ) * _)]
    apply Eliminate.ParitySpace.mono
    intro E _ hE
    have hc := hE.trans (bounds b).2
    rw [translate]
    have h (u : Secret k) (_ : u ∈ E) : score k p f E u ≤ score k p f D a :=
      hmax (E,u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
    apply (Finset.sum_le_sum h).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hn
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  have h : (2:ℝ)^depth b ≤ (c:ℝ) := by exact_mod_cast (bounds b).2
  rw [pow_succ,pow_two]
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) h) (by positivity)

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (hl : Hard dimension) (P : Polynomial ℕ)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))


include hl hf in
theorem secure (B : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (rewardPart j (plan j) (F j) (B.eval j)))) := by
  let Q : Polynomial ℕ := (B+1)*2
  choose D a hd hu using fun j ↦ finite j (plan j) (F j) (B.eval j)
  have ht (j) : (D j).card ≤ Q.eval j := by simpa [Q] using hd j
  have hs := Eliminate.Sampler.SecurityBound.secure F plan
    (fun j ↦ Cost.generator j (plan j) (F j) (D j) (a j)) P (Cost.budget P Q) hl hf
    (fun j ↦ Cost.small j _ _ (hf j) _ (ht j) _)
  refine negligible_of_le ?_ (negligible_polynomial_mul hs (Q^3))
  intro j
  apply (ENNReal.ofReal_le_ofReal (hu j)).trans
  rw [ENNReal.ofReal_mul (by positivity),← Nat.cast_pow,ENNReal.ofReal_natCast]
  simp only [Q,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,score,le_refl]

variable (t : ℕ) (r : Generator k)

noncomputable def rate (b d m : ℕ) :=
  expectation (source k) fun y ↦
    if ((DegreeBound.Remains k f y p t r b d m ∧ DegreeBound.Rare k f y d) ∧
        InterpolationBound.Sparse k p f d y) ∧ ¬SmallImage (update k p f y) d then
      reward k f y (actual k y) else 0

theorem compare (b d m : ℕ) :
    rate k p (F k) t r b d m ≤ wins k (F k) ∧
    wins k (F k) - rate k p (F k) t r b d m ≤
      (wins k (F k) - InterpolationBound.rate k p (F k) t r b d m) +
        expectation (source k) (rewardPart k p (F k) d) := by
  rw [Correction.diagonal,rate,InterpolationBound.rate]
  constructor
  · apply Span.mono_E
    intro y
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro y
  unfold rewardPart reward
  split_ifs <;> norm_num
  tauto

variable (T B D M C : Polynomial ℕ) (gen : ∀ j, Generator j)
  (hs : ∀ j, Small j (gen j) C)

include hl hf hs in
theorem negligible_loss :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (plan j) (F j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j))) := by
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ _ _ _ _ _).2)
    (negligible_ofReal_add (InterpolationBound.negligible_loss F plan hl P hf T B D M C gen hs)
      (secure F plan hl P hf D))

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

include hl hs in
theorem circular_iff :
    Circular ↔ ∀ (A : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (A.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (rate j (plan j) (G j) (T.eval j) (gen j) (B.eval j) (D.eval j) (M.eval j))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h A G hg
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ G _ _ _ _ _).1)
      (h A G hg)
  intro h A G hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h A G hg)
    (negligible_loss G plan hl A hg T B D M C gen hs))
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.ParityBound
