import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFoldAgreement

/-! # A necessary prediction gap for any failure of fresh GSW security -/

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



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem unpredictable_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ P K M : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (p : Pivot i) (L : Schedule i)
          (g : Fin (M.eval i) → System i → Secret i),
          lowSchedule i L → scheduleReady i L (P.eval i) →
          (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (K.eval i)) →
          equationRisk i f (narrowPrecision i) + agreementMass i hk r p L f g ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure hl hn
  refine ⟨J,fun P K M ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := star_hint_hard hl P K M
  refine ⟨_,negligible_ofReal_add hδ (negligible_ofReal_add hε hδ),?_⟩
  apply ((h ((Polynomial.X+1)^4)).and_eventually hs).mono
  rintro i ⟨⟨f,hf,hr,_⟩,hi'⟩
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at hr
  refine ⟨f,hf,?_⟩
  intro hk r p L g ho hg ht
  exact add_le_add hr ((fold_agreement_bound i hk r p L f g).trans
    (add_le_add (hi' hk r p L g ho hg ht) hr))

theorem circular_of_star_prediction (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P K M R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (p : Pivot i) (L : Schedule i)
          (g : Fin (M.eval i) → System i → Secret i),
          lowSchedule i L ∧ scheduleReady i L (P.eval i) ∧
          (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (K.eval i)) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + agreementMass i hk r p L f g)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := unpredictable_of_failure hl hn
  obtain ⟨P,K,M,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ P K M
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,p,L,g,ho,hg,hu,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r p L g ho hg hu) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
