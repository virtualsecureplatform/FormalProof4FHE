import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothTrial

/-! # Simultaneous concentration for polynomial lists of displacements -/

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


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

theorem change_loss_bound (r b : ℕ) (f : System k → Secret k)
    (S : Fin n → Finset (Fin N)) (g : Fin n → System k → Secret k)
    (z : Fin n → Displacement k) :
    changeLoss k r b f S g z ≤ equationRisk k f (r+b) +
      ∑ j, smoothedRate k r (S j) (g j) (z j) := by
  simp only [changeLoss,smoothedRate,← Span.sum_E,← Finset.expect_sum_comm]
  rw [← expectation_const ($ᵗ Secret k) (equationRisk k f (r+b)),← expectation_add]
  apply Span.mono_E
  intro s
  unfold equationRisk
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← expectation_const (boxLaw k r) (if decodes k f (r+b) A then (0:ℝ) else 1),
    ← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support (boxLaw k r)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact change_point k r b f S g z s A _ (unpack_in_box k r x hx)
  simp [probOutput_eq_zero_of_not_mem_support hx]

def eligibleChanges (d b J : ℕ) (S : Fin n → Finset (Fin N))
    (g : Fin n → System k → Secret k) (z : Fin n → Displacement k) :=
  0 < d ∧ ∀ j, 2*d ≤ (S j).card ∧ smallMove k b (z j) ∧
    ∀ o, Builds (systemWires k) {fun X ↦ g j X o} J

theorem smooth_menu {dim : ℕ → ℕ} (hl : Hard dim) (K M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (r b : ℕ) (f : System i → Secret i)
        (S : Fin (M.eval i) → Finset (Fin (dimension i))) (g : Fin (M.eval i) → System i → Secret i)
        (z : Fin (M.eval i) → Displacement i),
        2*Fintype.card (Edge i)*(narrowPrecision i+b) ≤ r →
        eligibleChanges i (dim i) b (K.eval i) S g z →
        changeLoss i r b f S g z ≤ equationRisk i f (r+b) + ε i := by
  obtain ⟨ε,hε,h⟩ := smoothed_hard hl K
  refine ⟨_,scaled M hε,?_⟩
  filter_upwards [h] with i hi'
  rintro r b f S g z hr ⟨hd,hg⟩
  refine (change_loss_bound i r b f S g z).trans (add_le_add le_rfl ?_)
  refine le_trans (b := ∑ _ : Fin (M.eval i), ε i) (Finset.sum_le_sum ?_) ?_
  · intro j _
    obtain ⟨hs,hz,hc⟩ := hg j
    exact hi' r b (S j) (g j) (z j) hd hs hr hz hc
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
