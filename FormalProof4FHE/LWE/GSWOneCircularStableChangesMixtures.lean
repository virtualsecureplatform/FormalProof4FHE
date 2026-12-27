import FormalProof4FHE.LWE.GSWOneCircularStableChangesRecords

/-! # Private coins and a common error bound -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StableChanges
open Filter
open RareShift (step diff Fixed chance touch)
open LocalChanges (Bound)
open WeightedChanges (Budget)
open PairCertificates (Admits)

open OracleComp BoundedMoment

noncomputable def fee (q B δ R : ℝ) (t : ℕ) := 2^t*δ + B/(1-2*q*R) * R⁻¹^t

section

variable {X J : Type} [AddCommGroup X] [Fintype J] (d : J → X)
  {B q δ R : ℝ} {f : X → ℝ}

def Approx (q B δ : ℝ) (f : X → ℝ) :=
  ∃ g, Budget d q B g ∧ ∀ v, |f v - g v| ≤ δ

def Mixture (q B δ : ℝ) (f : X → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (μ : ProbComp I) (g : I → X → ℝ),
    (∀ i, Approx d q B δ (g i)) ∧ ∀ v, f v = expectation μ (fun i ↦ g i v)

theorem exact_sum (h : Budget d q B f) : Mixture d q B 0 f :=
  ⟨Unit,inferInstance,pure (),fun _ ↦ f,fun _ ↦ ⟨f,h,by simp⟩,
    fun _ ↦ (expectation_const _ _).symm⟩

theorem approx (h : Approx d q B δ f) : Mixture d q B δ f :=
  ⟨Unit,inferInstance,pure (),fun _ ↦ f,fun _ ↦ h,fun _ ↦ (expectation_const _ _).symm⟩

variable [Fintype X] [Nonempty J]

theorem power (hR : 0 < R) (hr : 2*q*R < 1) (h : Mixture d q B δ f) (t : ℕ) :
    Bound d t (fee q B δ R t) f := by
  obtain ⟨I,hI,μ,g,hg,he⟩ := h
  rw [funext he]
  apply LocalChanges.fixed
  intro i
  obtain ⟨u,hu,hi⟩ := hg i
  exact LocalChanges.perturb d (WeightedChanges.power d hR hr hu t) hi

end

section

variable {ε δ f : ℕ → ℝ} {q : ℝ}

theorem negligible_bound (hq : q < 1/2) (P : Polynomial ℕ)
    (hε : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i))) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ᶠ i in atTop, ∀ R : ℝ, 0 < R → 2*q*R < 1 → ∀ t : ℕ,
      f i ≤ (2^t-1)*ε i + (fee q ↑(P.eval i) (δ i) R t + fee q ↑(P.eval i) (δ i) R t)) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  obtain ⟨R,hR,hr⟩ := WeightedChanges.parameter hq
  have hp : 0 < R := by linarith
  have hc : 0 ≤ 2/(1-2*q*R) := div_nonneg (by norm_num) (sub_pos.mpr hr).le
  have hn : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine WeightedChanges.polynomial hR hc P
    (negligible_ofReal_add hn (negligible_ofReal_add hδ hδ)) hf ?_
  filter_upwards [he] with i hi
  intro t
  refine (hi R hp hr t).trans ?_
  have hx : (2^t-1)*ε i ≤ 2^t * max (ε i) 0 := by
    have hu : 0 ≤ (2:ℝ)^t - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hu).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (le_max_right _ _))
  unfold fee
  simp only [div_eq_mul_inv]
  linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.StableChanges
