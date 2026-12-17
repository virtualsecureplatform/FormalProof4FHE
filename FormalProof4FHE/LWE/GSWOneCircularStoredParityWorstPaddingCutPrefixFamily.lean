import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPrefixNative

/-! # A necessary ambiguity on genuine LWE systems -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}


open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Disclosure.Selective.Counts (radixSize)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem global_prefix_iff (u : Centers k m) (F : System k → Bool)
    (Q : (Fin m → Bool) → Questions k n) (s : Secret k) (X : System k)
    (h : fullPrefixes k u F Q d s X) (p : Fin m → Bool) :
    (∃ t, F (labelInput k t X) = true ∧ p = t ∘ u) ↔
      p = s ∘ u ∨ p = (fun i ↦ !(s (u i))) := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases (h.1 t).mp ht with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨s,(h.1 s).mpr (.inl rfl),rfl⟩
  exact ⟨fun i ↦ !s i,(h.1 _).mpr (.inr rfl),rfl⟩

theorem full_prefixes_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ (L P : Polynomial ℕ) (d : ℕ), ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) ∧ soundTest i F (narrowPrecision i) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) {m : ℕ} (u : Centers i m)
          (U : (Fin m → Bool) → Questions i (L.eval i)), 2^m ≤ P.eval i →
          cutRisk i F (narrowPrecision i) + prefixLoss i u F U hk r d ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure hl hn
  refine ⟨testCost J,fun L P d ↦ ?_⟩
  obtain ⟨ε,hε,he⟩ := prefix_native_bound hl L P d
  have ht := negligible_ofReal_add hδ hδ
  refine ⟨_,negligible_ofReal_add ht (negligible_ofReal_add ht
    (scaled P (negligible_ofReal_add ht hε))),?_⟩
  let Q : Polynomial ℕ := (Polynomial.X+1)^4
  apply ((h (2*Q+size)).and_eventually
    ((separated_eventually (2*Q)).and (eventually_ge_atTop 3))).mono
  rintro i ⟨⟨g,hg,_,p,hr⟩,hd,hk⟩
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq] at hr
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat] at hd
  have hq : Q.eval i = narrowPrecision i := by
    rw [show Q = (Polynomial.X+1)^4 from rfl,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    rfl
  rw [hq] at hr hd
  have hb : 4*narrowPrecision i < radixSize i := by omega
  let F := accepts i g (narrowPrecision i)
  have hf : cutRisk i F (narrowPrecision i) ≤ δ i + δ i := by
    refine (cut_risk_bound i (by omega) g p _ hb).trans ?_
    rw [two_mul]
    exact add_le_add hr hr
  refine ⟨F,accepts_gates i (by omega) g J hg _,accepts_sound i g _,?_⟩
  intro hi' r m u U hm
  exact add_le_add hf ((he i hi' r u F U hm).trans (add_le_add hf
    (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) (Nat.cast_nonneg _))))

theorem circular_of_prefix_loss (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ (L P R : Polynomial ℕ) (d : ℕ),
      ∀ᶠ i in atTop, ∀ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) → soundTest i F (narrowPrecision i) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (m : ℕ) (u : Centers i m)
          (U : (Fin m → Bool) → Questions i (L.eval i)), 2^m ≤ P.eval i ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (cutRisk i F (narrowPrecision i) + prefixLoss i u F U hk r d)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := full_prefixes_of_failure hl hn
  obtain ⟨L,P,R,d,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ L P d
  obtain ⟨i,⟨F,hF,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,m,u,U,hm,ha⟩ := ht F hF hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r u U hm) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
