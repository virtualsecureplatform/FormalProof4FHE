import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCapped

/-! # Binary LWE bounds fixed-point mass at every negligible cap -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Capped
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)

open Distinct (Seeds)
open Sampler.Gates (Generator)
variable (p : Plan k) (f : Guess k) (r : Generator k)
local notation "G" => fun x : Batch k ↦ step k p f (save x)


open Sampler.Counting (realRate refRate)
open Filter
open scoped Topology

variable (c : Sample k → ℝ) (hc : ∀ x, 0 ≤ c x)

noncomputable def event (x : Sample k) : ℝ :=
  Capped.mass ((G) x.2) (r (save x.2)) (c x)

noncomputable def rate := expectation (source k) (event k p f r c)

include hc
variable {m : ℕ}
theorem lower (i : Fin m) :
    rate k p f r c ≤ (𝔼 a, realRate k p f r a i) + m * expectation (source k) c := by
  have h : (𝔼 a, realRate k p f r a i) =
      expectation (source k) (fun x ↦ 𝔼 a, Sampler.score ((G) x.2) (r (save x.2)) a i) := by
    simp only [realRate,expectation,← Finset.mul_expect,Finset.expect_sum_comm]
  rw [h,rate,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  exact Capped.bound _ _ _ (hc x) _

theorem finite (m : ℕ) (hm : 0 < m) :
    ∃ (a : Seeds N m) (i : Fin m), rate k p f r c ≤ 1/(m:ℝ) +
      (|realRate k p f r a i - refRate k p f r a i| + m * expectation (source k) c) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F := fun z : Seeds N m × Fin m ↦ |realRate k p f r z.1 z.2 - refRate k p f r z.1 z.2|
  obtain ⟨⟨a,i⟩,_,ha⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨a,i,?_⟩
  have h : rate k p f r c ≤ (𝔼 j : Fin m, 𝔼 y, realRate k p f r y j) + m * expectation (source k) c := by
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) ((m:ℝ) * expectation (source k) c),
      ← Finset.expect_add_distrib]
    exact Finset.le_expect Finset.univ_nonempty fun j _ ↦ lower k p f r c hc j
  rw [Finset.expect_comm] at h
  have hu (y : Seeds N m) : (𝔼 j, realRate k p f r y j) ≤ 1/(m:ℝ) + F (a,i) := by
    have hb : (𝔼 j, refRate k p f r y j) ≤ 1/(m:ℝ) := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      exact div_le_div_of_nonneg_right (Sampler.Counting.upper k p f r y) (by positivity)
    refine le_trans ?_ (add_le_add hb le_rfl)
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) (F (a,i)),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun j _ ↦ ?_
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (ha (y,j) (Finset.mem_univ _)))
  rw [← add_assoc]
  exact h.trans (add_le_add (Finset.expect_le Finset.univ_nonempty fun y _ ↦ hu y) le_rfl)

omit hc
variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (R : ∀ j, Generator j) (P B L : Polynomial ℕ)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
  (hsamp : ∀ j, Sampler.Gates.Small j (R j) B)
  (C : ∀ j, Sample j → ℝ) (hnn : ∀ j x, 0 ≤ C j x)
  (hsmall : negligible (fun j ↦ ENNReal.ofReal (expectation (source j) (C j))))
include hl hf hsamp hnn hsmall

theorem truncated (hlp : ∀ j, 0 < L.eval j) :
    negligible (fun j ↦ ENNReal.ofReal
      (Capped.rate j (plan j) (F j) (R j) (C j) - 1 / ((L.eval j : ℕ) : ℝ))) := by
  choose a i hi using fun j ↦ Capped.finite j (plan j) (F j) (R j) (C j) (hnn j) (L.eval j) (hlp j)
  have hs : negligible (fun j ↦ ENNReal.ofReal
      (((L.eval j : ℕ) : ℝ) * expectation (source j) (C j))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hsmall L)
    intro j
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine negligible_of_le ?_ (negligible_ofReal_add (Sampler.SecurityBound.indistinguishable F plan R P B L hl hf hsamp a i) hs)
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr (hi j))

theorem secure :
    negligible (fun j ↦ ENNReal.ofReal (Capped.rate j (plan j) (F j) (R j) (C j))) := by
  let r := fun j ↦ Capped.rate j (plan j) (F j) (R j) (C j)
  have hr (j) : 0 ≤ r j := by
    unfold r Capped.rate expectation
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    exact Capped.nonneg _ _ _ (hnn j _)
  rw [negligible_ofReal_iff hr]
  intro b
  let M' : Polynomial ℕ := (Polynomial.X + 1)^(b+1)
  have hp (j) : 0 < M'.eval j := by simp [M']
  let u := fun j ↦ max (r j - 1 / ((M'.eval j : ℕ) : ℝ)) 0
  have hu (j) : 0 ≤ u j := le_max_right _ _
  have hn : negligible (fun j ↦ ENNReal.ofReal (u j)) := by
    refine negligible_of_le ?_ (truncated F plan R P B M' hl hf hsamp C hnn hsmall hp)
    intro j
    unfold u r
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  have ht := (negligible_ofReal_iff hu).mp hn b
  have hs : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hs
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hr j)) ?_ hj
  refine Eventually.of_forall fun j ↦ ?_
  have he : r j ≤ u j + 1 / ((M'.eval j : ℕ) : ℝ) := sub_le_iff_le_add.mp (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hex : ((M'.eval j : ℕ) : ℝ) = ((j:ℝ)+1)^(b+1) := by simp [M']
  rw [hex,pow_succ,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Capped
