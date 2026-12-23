import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDistinctGates

/-! # Comparing accessible fixed points in LWE and uniform batches -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Counting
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

open Distinct (Seeds test score)
variable (p : Plan k) (f : Guess k)
local notation "G" => fun x : Batch k ↦ step k p f (save x)

theorem uniform_count :
    (𝔼 x : Batch k, ((roots ((G) x)).card : ℝ)) = 1 := by
  have h (a : Secret k) :
      (𝔼 x : Batch k, if (G) x a = a then (1:ℝ) else 0) =
        𝔼 x : Batch k, if f (save x) = a then (1:ℝ) else 0 := by
    refine Fintype.expect_equiv (Equiv.addRight ((delta k p a,0) : Batch k)) _ _ fun x ↦ ?_
    rcases x with ⟨A,b⟩
    simp only [step,query,unpack,readView_storeTranscript,Equiv.coe_addRight,Prod.mk_add_mk,add_zero]
  have hh (g : Map N) : ((roots g).card : ℝ) =
      ∑ a, if g a = a then (1:ℝ) else 0 := by simp [roots]
  simp only [hh]
  rw [Finset.expect_sum_comm]
  simp_rw [h]
  rw [← Finset.expect_sum_comm]
  simp

noncomputable def event (x : Sample k) : ℝ :=
  if Flat ((G) x.2) ∧ (G) x.2 x.1 = x.1 then 1 else 0

noncomputable def rate := expectation (source k) (event k p f)

noncomputable def draw (x : Sample k) := chance ((G) x.2) x.1

noncomputable def success := expectation (source k) (draw k p f)

theorem average :
    success k p f = 𝔼 a, Plain.chance k (Compile.guess k p f a) := by
  have he (a : Secret k) : Plain.chance k (Compile.guess k p f a) =
      expectation (source k) (fun x ↦ if solve ((G) x.2) a = x.1 then (1:ℝ) else 0) := by
    unfold Plain.chance Plain.score source
    apply congrArg (expectation _)
    funext x
    rw [Correction.output]
    exact if_congr Iff.rfl rfl rfl
  simp_rw [he]
  simp only [success,draw,chance,expectation,← Finset.mul_expect,Finset.expect_sum_comm]

variable {m : ℕ}

noncomputable def realRate (a : Seeds N m) (i : Fin m) :=
  expectation (source k) (fun x ↦ score ((G) x.2) a i)

noncomputable def refRate (a : Seeds N m) (i : Fin m) :=
  𝔼 x : Batch k, score ((G) x) a i

theorem lower (i : Fin m) :
    rate k p f ≤ (𝔼 a, realRate k p f a i) + m * success k p f := by
  have h : (𝔼 a, realRate k p f a i) =
      expectation (source k) (fun x ↦ 𝔼 a, score ((G) x.2) a i) := by
    simp only [realRate,expectation,← Finset.mul_expect,Finset.expect_sum_comm]
  rw [h,success,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  exact Distinct.bound _ _ _

theorem upper (a : Seeds N m) :
    ∑ i, refRate k p f a i ≤ 1 := by
  unfold refRate
  rw [← Finset.expect_sum_comm,← uniform_count k p f]
  exact Finset.expect_le_expect fun _ _ ↦ Distinct.count _ _

theorem finite (m : ℕ) (hm : 0 < m) :
    ∃ (a : Seeds N m) (i : Fin m), rate k p f ≤ 1/(m:ℝ) +
      (|realRate k p f a i - refRate k p f a i| + m * success k p f) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F := fun z : Seeds N m × Fin m ↦ |realRate k p f z.1 z.2 - refRate k p f z.1 z.2|
  obtain ⟨⟨a,i⟩,_,ha⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨a,i,?_⟩
  have h : rate k p f ≤ (𝔼 j : Fin m, 𝔼 y, realRate k p f y j) + m * success k p f := by
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) ((m:ℝ) * success k p f),
      ← Finset.expect_add_distrib]
    exact Finset.le_expect Finset.univ_nonempty fun j _ ↦ lower k p f j
  rw [Finset.expect_comm] at h
  have hu (y : Seeds N m) : (𝔼 j, realRate k p f y j) ≤ 1/(m:ℝ) + F (a,i) := by
    have hb : (𝔼 j, refRate k p f y j) ≤ 1/(m:ℝ) := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      exact div_le_div_of_nonneg_right (upper k p f y) (by positivity)
    refine le_trans ?_ (add_le_add hb le_rfl)
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin m)) (F (a,i)),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun j _ ↦ ?_
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (ha (y,j) (Finset.mem_univ _)))
  rw [← add_assoc]
  exact h.trans (add_le_add (Finset.expect_le Finset.univ_nonempty fun y _ ↦ hu y) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Counting
