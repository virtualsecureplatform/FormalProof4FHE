import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSamplerGates

/-! # Comparing accessible fixed points in LWE and uniform batches -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Counting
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

open Distinct (Seeds)
open Sampler.Gates (Generator)
variable (p : Plan k) (f : Guess k) (r : Generator k)
local notation "G" => fun x : Batch k ↦ step k p f (save x)

noncomputable def event (x : Sample k) : ℝ :=
  credit ((G) x.2) (r (save x.2)) x.1

noncomputable def rate := expectation (source k) (event k p f r)
noncomputable def draw (x : Sample k) := prob (r (save x.2)) x.1
noncomputable def success := expectation (source k) (draw k r)
theorem average :
    success k r = 𝔼 a, Plain.chance k (fun v ↦ r v a) := by
  have he (a : Secret k) : Plain.chance k (fun v ↦ r v a) =
      expectation (source k) (fun x ↦ if r (save x.2) a = x.1 then (1:ℝ) else 0) := by
    unfold Plain.chance Plain.score source
    apply congrArg (expectation _)
    funext x
    rw [Correction.output]
  simp_rw [he]
  simp only [success,draw,prob,expectation,← Finset.mul_expect,Finset.expect_sum_comm]

variable {m : ℕ}

noncomputable def realRate (a : Seeds N m) (i : Fin m) :=
  expectation (source k) (fun x ↦ Sampler.score ((G) x.2) (r (save x.2)) a i)

noncomputable def refRate (a : Seeds N m) (i : Fin m) :=
  𝔼 x : Batch k, Sampler.score ((G) x) (r (save x)) a i

theorem lower (i : Fin m) :
    rate k p f r ≤ (𝔼 a, realRate k p f r a i) + m * success k r := by
  have h : (𝔼 a, realRate k p f r a i) =
      expectation (source k) (fun x ↦ 𝔼 a, Sampler.score ((G) x.2) (r (save x.2)) a i) := by
    simp only [realRate,expectation,← Finset.mul_expect,Finset.expect_sum_comm]
  rw [h,success,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  exact Sampler.bound _ _ _ _

theorem upper (a : Seeds N m) :
    ∑ i, refRate k p f r a i ≤ 1 := by
  unfold refRate
  rw [← Finset.expect_sum_comm,← Eliminate.Counting.uniform_count k p f]
  exact Finset.expect_le_expect fun _ _ ↦ Sampler.count _ _ _

theorem finite (m : ℕ) (hm : 0 < m) :
    ∃ (a : Seeds N m) (i : Fin m), rate k p f r ≤ 1/(m:ℝ) +
      (|realRate k p f r a i - refRate k p f r a i| + m * success k r) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F := fun z : Seeds N m × Fin m ↦ |realRate k p f r z.1 z.2 - refRate k p f r z.1 z.2|
  obtain ⟨⟨a,i⟩,_,ha⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨a,i,?_⟩
  have h : rate k p f r ≤ (𝔼 j : Fin m, 𝔼 y, realRate k p f r y j) + m * success k r := by
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) ((m:ℝ) * success k r),
      ← Finset.expect_add_distrib]
    exact Finset.le_expect Finset.univ_nonempty fun j _ ↦ lower k p f r j
  rw [Finset.expect_comm] at h
  have hu (y : Seeds N m) : (𝔼 j, realRate k p f r y j) ≤ 1/(m:ℝ) + F (a,i) := by
    have hb : (𝔼 j, refRate k p f r y j) ≤ 1/(m:ℝ) := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      exact div_le_div_of_nonneg_right (upper k p f r y) (by positivity)
    refine le_trans ?_ (add_le_add hb le_rfl)
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) (F (a,i)),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun j _ ↦ ?_
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (ha (y,j) (Finset.mem_univ _)))
  rw [← add_assoc]
  exact h.trans (add_le_add (Finset.expect_le Finset.univ_nonempty fun y _ ↦ hu y) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Counting
