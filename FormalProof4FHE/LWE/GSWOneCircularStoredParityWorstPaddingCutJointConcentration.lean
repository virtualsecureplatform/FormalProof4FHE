import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointDistance

/-! # Concentration forced by failure of the original circular game -/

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


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)

theorem concentration_of_failure {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (S : Finset (Fin (dimension i))) (g : System i → Secret i),
          0 < dim i → 2*dim i ≤ S.card →
          (∀ o, Builds (systemWires i) {fun X ↦ g X o} (K.eval i)) →
          equationRisk i f (narrowPrecision i) + atypicalRate i hk r S f g ≤ ε i := by
  obtain ⟨J,hJ⟩ := joint_independence_of_failure hfit hl hn
  refine ⟨J,fun K ↦ ?_⟩
  obtain ⟨ε,hε,h⟩ := hJ (hitBudget K)
  have ht := negligible_ofReal_add hε
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold
  refine ⟨_,scaled 4 ht,?_⟩
  apply (h.and_eventually hit_room).mono
  rintro i ⟨⟨f,hf,hh⟩,hi'⟩
  refine ⟨f,hf,?_⟩
  intro hk r S g hd hs hg
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  apply atypical_bound i hk r S f g hd hs (ε i)
  intro U P hu hv c t
  exact hh hk r U S _ hu hv (hit_gates i P g c t K hg hi')

theorem circular_of_atypical_distance {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim)
    (h : ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (S : Finset (Fin (dimension i))) (g : System i → Secret i),
          0 < dim i ∧ 2*dim i ≤ S.card ∧
          (∀ o, Builds (systemWires i) {fun X ↦ g X o} (K.eval i)) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + atypicalRate i hk r S f g)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := concentration_of_failure hfit hl hn
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ K
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,S,g,hd,hv,hg,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r S g hd hv hg) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
