import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCappedIteration

/-! # Comparing the planted basin with every other fixed-point basin -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.CappedBasin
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


open Feedback.CappedIteration (basin share)
variable (x : Sample k)

theorem growth {i : ℕ} (hi : i ≤ t) (y : Secret k) (hy : update k p f x y = y) :
    basin k p f i x y ≤ basin k p f t x y := by
  unfold basin prob
  apply Finset.expect_le_expect
  intro a _
  split
  next ha =>
    have he : (update k p f x)^[t] a = y := by
      rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply,ha]
      exact Function.iterate_fixed hy _
    rw [ite_eq_left he]
  split <;> norm_num

theorem monotone {i : ℕ} (hi : i ≤ t) (hs : update k p f x x.1 = x.1) :
    share k p f i x ≤ share k p f t x := by
  apply Finset.sum_le_sum
  intro y hy
  exact min_le_min (growth k p f t x hi y (Finset.mem_filter.mp hy).2)
    (growth k p f t x hi _ hs)

def Comparable (b : ℕ) (y : Secret k) : Prop :=
  update k p f x y = y ∧ basin k p f t x y ≤ (b:ℝ) * basin k p f t x x.1

noncomputable def reach (b : ℕ) :=
  𝔼 a, if Comparable k p f t x b ((update k p f x)^[t] a) then (1:ℝ) else 0

theorem law (b : ℕ) :
    reach k p f t x b =
      ∑ y ∈ (roots (update k p f x)).filter (Comparable k p f t x b), basin k p f t x y := by
  unfold reach basin prob
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq,roots,Finset.mem_filter,Finset.mem_univ,true_and]
  apply if_congr _ rfl rfl
  exact ⟨fun h ↦ ⟨h.1,h⟩,And.right⟩

theorem le_share (b : ℕ) (hb : 1 ≤ b) :
    reach k p f t x b ≤ (b:ℝ) * share k p f t x := by
  rw [law,CappedIteration.share,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (Comparable k p f t x b) (roots (update k p f x))) ?_)
  rotate_left
  · intros; exact mul_nonneg (Nat.cast_nonneg _) (le_min (nn _ _) (nn _ _))
  apply Finset.sum_le_sum
  intro y hy
  have h := (Finset.mem_filter.mp hy).2
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg b)]
  exact le_min (le_mul_of_one_le_left (nn _ _) (by exact_mod_cast hb)) h.2

/-- The time and the relative basin threshold may depend on the draw.
The two integer factors bound relative size and reciprocal reach. -/
def Reached (d : ℕ) : Prop :=
  ∃ i ≤ t, ∃ b m : ℕ, 1 ≤ b ∧ m*b ≤ d ∧ 1 ≤ (m:ℝ) * reach k p f i x b

theorem paid (d : ℕ) (hw : f (save (x.2 + actual k x)) = x.1)
    (h : Reached k p f t x d) : 1 ≤ (d:ℝ) * share k p f t x := by
  obtain ⟨i,hi,b,m,hb,hm,hr⟩ := h
  have hs := (Basin.correct k p f x).trans hw
  apply (hr.trans (mul_le_mul_of_nonneg_left (le_share k p f i x b hb)
    (Nat.cast_nonneg m))).trans
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hm) (monotone k p f t x hi hs)
    (Capped.nonneg _ _ _ (nn _ _)) (Nat.cast_nonneg _)

noncomputable def explained (d : ℕ) (y : Sample k) :=
  if Reached k p f t y d then reward k f y (actual k y) else 0

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (P : Polynomial ℕ)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))

include hl hf in
theorem secure (T D : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (explained j (plan j) (F j) (T.eval j) (D.eval j)))) := by
  have hn : negligible (fun j ↦ ENNReal.ofReal
      (((D.eval j : ℕ) : ℝ) * expectation (source j)
        (share j (plan j) (F j) (T.eval j)))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (CappedIteration.small F plan P hl hf T) D)
    intro j
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine negligible_of_le ?_ hn
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro y
  have hp : 0 ≤ share j (plan j) (F j) (T.eval j) y :=
    Capped.nonneg _ _ _ (nn _ _)
  unfold explained reward
  split_ifs with hc hy
  · exact paid _ _ _ _ _ _ hy hc
  · exact mul_nonneg (Nat.cast_nonneg _) hp
  · exact mul_nonneg (Nat.cast_nonneg _) hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.CappedBasin
