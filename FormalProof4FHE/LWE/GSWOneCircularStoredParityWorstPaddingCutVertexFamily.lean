import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexAdaptive

/-! # A necessary loss of agreement after every small set of vertices is fixed -/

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


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem vertex_instability_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K M P Q : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (V : Observation i)
          (g : Fin (M.eval i) → System i → Secret i),
          regularObservation i V → Real.exp (∑ j, boundaryMass i V j) ≤ ((P.eval i : ℕ):ℝ) →
          (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (K.eval i)) →
          equationRisk i f (narrowPrecision i) + preservationMass i hk r V (Q.eval i) f g ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure hl hn
  refine ⟨J,fun K M P Q ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := certified_hard hl K M P Q
  refine ⟨_,negligible_ofReal_add hδ (negligible_ofReal_add hε hδ),?_⟩
  apply ((h ((Polynomial.X+1)^4)).and_eventually hs).mono
  rintro i ⟨⟨f,hf,hr,_⟩,hi'⟩
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at hr
  refine ⟨f,hf,?_⟩
  intro hk r V g hv hp ht
  exact add_le_add hr ((preservation_bound i hk r V (Q.eval i) f g).trans
    (add_le_add (hi' hk r V g hv hp ht) hr))

theorem circular_of_vertex_preservation (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ K M P Q R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (V : Observation i)
          (g : Fin (M.eval i) → System i → Secret i),
          regularObservation i V ∧ Real.exp (∑ j, boundaryMass i V j) ≤ ((P.eval i : ℕ):ℝ) ∧
          (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (K.eval i)) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + preservationMass i hk r V (Q.eval i) f g)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := vertex_instability_of_failure hl hn
  obtain ⟨K,M,P,Q,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ K M P Q
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,V,g,hv,hp,hu,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r V g hv hp hu) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
