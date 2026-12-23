import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSplitGates

/-! # Security for a sum of two responses on the same fresh key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.SplitBound
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)




open Eliminate.Split
open Eliminate.ParitySpace (SmallImage trial)
open Feedback.Basin (update)
open ParityBound (depth bounds)

variable (p : Plan k) (h u : Guess k)

def Applies (b : ℕ) (x : Sample k) :=
  SmallImage (update k p h x) b ∧ Simple (update k p u x) b x.1

noncomputable def rewardPart (b : ℕ) (x : Sample k) :=
  if Applies k p h u b x then reward k (Cost.sumGuess k h u) x (actual k x) else 0

noncomputable def amount (x : Sample k) (D : Finset (Secret k)) :=
  Eliminate.Split.total (update k p h x) (update k p u x) D x.1

theorem point (b : ℕ) (x : Sample k) :
    rewardPart k p h u b x ≤ ((2:ℝ)^depth b)^4 * trial (depth b) (amount k p h u x) := by
  have hn : 0 ≤ trial (depth b) (amount k p h u x) := by
    rw [← Eliminate.ParitySpace.const (n := N) (depth b) 0]
    exact Eliminate.ParitySpace.mono _ (fun _ _ _ ↦ Eliminate.Split.nonneg _ _ _ _)
  unfold rewardPart reward
  split_ifs with hc hy
  · obtain ⟨⟨U,hu,hm,hf⟩,m,hb,hl⟩ := hc
    have hs : join (update k p h x) (update k p u x) x.1 = x.1 :=
      (Basin.correct k p (Cost.sumGuess k h u) x).trans hy
    exact Eliminate.Split.expected _ _ _ hs _
      ⟨U,hu,hm.trans (bounds b).1,hf⟩ ⟨m,hb.trans (bounds b).1,hl⟩
  · exact mul_nonneg (by positivity) hn
  · exact mul_nonneg (by positivity) hn

noncomputable def score (D : Finset (Secret k)) (a z : Secret k) :=
  Eliminate.Sampler.Counting.rate k p (Cost.sumGuess k h u) (Cost.generator k p h u D a z)

theorem translate (D : Finset (Secret k)) :
    expectation (source k) (fun x ↦ amount k p h u x D) =
      ∑ a ∈ D, 𝔼 z, score k p h u D a z := by
  simp only [score,← SamplerResidual.translate,amount,Eliminate.Split.total,expectation,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Eliminate.Split.mean,← Finset.mul_expect,Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (f : Guess k) : step k p f (SamplerResidual.ordinary k p x) = update k p f x := by
    funext a
    simp only [SamplerResidual.ordinary,step,query,unpack,readView_storeTranscript,update]
    rw [sub_add_eq_add_sub]
  simp only [SamplerResidual.weight,Cost.generator,he]
  rfl

theorem finite (b : ℕ) :
    ∃ (D : Finset (Secret k)) (a z : Secret k), D.card ≤ (b+1)*2 ∧
      expectation (source k) (rewardPart k p h u b) ≤
        ((((b+1)*2 : ℕ) : ℝ)^5) * score k p h u D a z := by
  let c := (b+1)*2
  let U := (Finset.univ : Finset (Finset (Secret k) × Secret k × Secret k)).filter
    fun t ↦ t.1.card ≤ c
  have hne : U.Nonempty := ⟨(∅,Eliminate.origin N,Eliminate.origin N),by simp [U]⟩
  obtain ⟨⟨D,a,z⟩,ht,hmax⟩ := Finset.exists_max_image U
    (fun t ↦ score k p h u t.1 t.2.1 t.2.2) hne
  refine ⟨D,a,z,(Finset.mem_filter.mp ht).2,?_⟩
  have hn : 0 ≤ score k p h u D a z := by
    unfold score Eliminate.Sampler.Counting.rate expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Eliminate.Sampler.positive _ _ _)
  refine (Span.mono_E (source k) (point k p h u b)).trans ?_
  rw [expectation_const_mul,ParityBound.swap]
  have hu : trial (depth b) (fun E ↦ expectation (source k) (fun x ↦ amount k p h u x E)) ≤
      (c:ℝ) * score k p h u D a z := by
    rw [← Eliminate.ParitySpace.const (n := N) (depth b) ((c:ℝ) * _)]
    apply Eliminate.ParitySpace.mono
    intro E _ hE
    have hc := hE.trans (bounds b).2
    rw [translate]
    have he (x : Secret k) (_ : x ∈ E) :
        (𝔼 y, score k p h u E x y) ≤ score k p h u D a z :=
      Finset.expect_le Finset.univ_nonempty fun y _ ↦
        hmax (E,x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
    apply (Finset.sum_le_sum he).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hn
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  rw [← mul_assoc,pow_succ _ 4]
  apply mul_le_mul_of_nonneg_right _ hn
  have hp : (2:ℝ)^depth b ≤ (c:ℝ) := by exact_mod_cast (bounds b).2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (by positivity)

variable (H U : ∀ j, Guess j) (plan : ∀ j, Plan j) (hl : Hard dimension)
  (P R : Polynomial ℕ)
  (hh : ∀ j i, Builds (Circuit.wires j) {fun v ↦ H j v i} (P.eval j))
  (hu : ∀ j i, Builds (Circuit.wires j) {fun v ↦ U j v i} (R.eval j))

include hl hh hu in
theorem secure (B : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (rewardPart j (plan j) (H j) (U j) (B.eval j)))) := by
  let Q : Polynomial ℕ := (B+1)*2
  choose D a z hd he using fun j ↦ finite j (plan j) (H j) (U j) (B.eval j)
  have ht (j) : (D j).card ≤ Q.eval j := by simpa [Q] using hd j
  have hs := Eliminate.Sampler.SecurityBound.secure (fun j ↦ Cost.sumGuess j (H j) (U j)) plan
    (fun j ↦ Cost.generator j (plan j) (H j) (U j) (D j) (a j) (z j))
    (P+R+1) (Cost.budget P R Q) hl (fun j ↦ Cost.sumSize j _ _ (hh j) (hu j))
    (fun j ↦ Cost.small j _ _ _ (hh j) (hu j) _ (ht j) _ _)
  refine negligible_of_le ?_ (negligible_polynomial_mul hs (Q^5))
  intro j
  apply (ENNReal.ofReal_le_ofReal (he j)).trans
  rw [ENNReal.ofReal_mul (by positivity),← Nat.cast_pow,ENNReal.ofReal_natCast]
  simp only [Q,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,score,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.SplitBound
