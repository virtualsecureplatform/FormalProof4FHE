import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointDecoder

/-! # Joint independence forced by failure of circular security -/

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


open Tangent.Clique.Direct.MaskCell.Block (Dimension.raise_dimension)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)

theorem joint_independence_of_failure {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (U S : Finset (Fin (dimension i))) (g : JointTest i),
          U.card = dim i → U ⊆ S → (∀ t, Builds (systemWires i) {g t} (K.eval i)) →
          equationRisk i f (narrowPrecision i) + jointDeviation i hk r U S f g ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure (Dimension.raise_dimension hfit hl) hn
  refine ⟨J,fun K ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := joint_read_bound hl K
  refine ⟨_,negligible_ofReal_add hδ (negligible_ofReal_add hδ hε),?_⟩
  apply (h ((Polynomial.X+1)^4)).mono
  rintro i ⟨f,hf,hr,_⟩
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at hr
  refine ⟨f,hf,?_⟩
  intro hk r U S g hu hs' hg
  exact add_le_add hr ((hs i hk r U S f g hu hs' hg).trans (add_le_add hr le_rfl))

theorem circular_of_joint_deviation {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim)
    (h : ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (U S : Finset (Fin (dimension i))) (g : JointTest i),
          U.card = dim i ∧ U ⊆ S ∧ (∀ t, Builds (systemWires i) {g t} (K.eval i)) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + jointDeviation i hk r U S f g)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := joint_independence_of_failure hfit hl hn
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ K
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,U,S,g,hu,hv,hg,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r U S g hu hv hg) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
