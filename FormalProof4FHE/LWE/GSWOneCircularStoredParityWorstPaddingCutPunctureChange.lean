import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureLayout

/-! # Simultaneous changes of decoder answers on every block -/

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

noncomputable def changeFraction (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (f : System k → Secret k) :=
  𝔼 o ∈ S, (1 - selfAgreement k hk r S o f)

theorem fraction_bound (hk : 3 ≤ k) (r : Slots k) (S : Finset (Fin N))
    (hs : S.Nonempty) (f : System k → Secret k) (ε : ℝ)
    (h : ∀ o ∈ S, equationRisk k f (narrowPrecision k) +
      |2 * selfAgreement k hk r S o f - 1| ≤ ε) :
    equationRisk k f (narrowPrecision k) + |2 * changeFraction k hk r S f - 1| ≤ ε := by
  have he : 2 * changeFraction k hk r S f - 1 =
      𝔼 o ∈ S, (1 - 2 * selfAgreement k hk r S o f) := by
    simp only [changeFraction,Finset.expect_sub_distrib,Finset.expect_const hs,← Finset.mul_expect]
    ring
  rw [he]
  refine le_trans (add_le_add le_rfl (Finset.abs_expect_le _ _)) ?_
  rw [← Finset.expect_const hs (equationRisk k f (narrowPrecision k)),
    ← Finset.expect_add_distrib]
  conv_rhs => rw [← Finset.expect_const hs ε]
  apply Finset.expect_le_expect
  intro o ho
  rw [abs_sub_comm]
  exact h o ho

theorem half_change_of_failure {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ),
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (S : Finset (Fin (dimension i))), S.card = dim i+1 →
          (∀ o ∈ S, equationRisk i f (narrowPrecision i) +
            |2 * selfAgreement i hk r S o f - 1| ≤ ε i) ∧
          equationRisk i f (narrowPrecision i) + |2 * changeFraction i hk r S f - 1| ≤ ε i := by
  obtain ⟨J,hJ⟩ := bit_decorrelation_of_failure hfit hl hn
  obtain ⟨ε,hε,h⟩ := hJ J
  refine ⟨J,ε,hε,h.mono ?_⟩
  rintro i ⟨f,hf,ht⟩
  refine ⟨f,hf,?_⟩
  intro hk r S hS
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  refine (fun hh ↦ ⟨hh,fraction_bound i hk r S hs f (ε i) hh⟩) ?_
  intro o ho
  obtain ⟨σ,p,hp,he⟩ := puncture_layout i S o ho hS
  subst S
  subst o
  rw [self_bit]
  exact ht hk r σ p (fun _ X ↦ f X (σ (.inr p))) (fun _ ↦ hf _)

theorem circular_of_change_bias {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (S : Finset (Fin (dimension i))), S.card = dim i+1 ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + |2 * changeFraction i hk r S f - 1|)) :
    Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hs⟩ := half_change_of_failure hfit hl hn
  obtain ⟨R,hR⟩ := h J
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,S,hS,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r S hS).2 (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
