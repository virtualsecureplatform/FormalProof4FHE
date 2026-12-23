import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineCriterion
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDensityUpper

/-! # Negligible loss in replacing ordinary rows by uniform words -/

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

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

open scoped Topology

noncomputable def boxSlack (i : ℕ) : ℝ :=
  2 * (Fintype.card (Edge i) : ℝ) * ((narrowPrecision i : ℝ)/(2*rootRadius i+1))

theorem box_slack_small : negligible (fun i ↦ ENNReal.ofReal (boxSlack i)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by unfold boxSlack; positivity)]
  intro a
  have hv : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by unfold boxSlack; positivity) ?_ hv
  filter_upwards [root_dominates
    ((Polynomial.X+1)*Polynomial.X^a*smoothRadius 0)] with i hi'
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one] at hi'
  have he : (i+1)*i^a*(2*Fintype.card (Edge i)*narrowPrecision i) ≤ rootRadius i := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) hi'
    simpa using radius_fits i 0
  have hh : ((i:ℝ)+1)*i^a*(2*Fintype.card (Edge i)*(narrowPrecision i:ℝ)) ≤ rootRadius i := by
    exact_mod_cast he
  unfold boxSlack
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,show 0 ≤ (rootRadius i:ℝ) by positivity]

theorem basic_bound (F : System k → Bool) (ε : ℝ)
    (h : Disclosure.Selective.Counts.share E₀ (rootRadius k) (narrowPrecision k) *
      basicAccept k (rootRadius k) F ≤ density F + ε) :
    basicAccept k (rootRadius k) F ≤ density F + (ε + boxSlack k) := by
  have ha : basicAccept k (rootRadius k) F ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    apply Finset.expect_le Finset.univ_nonempty
    intro A _
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    unfold flag
    split <;> norm_num
  have hn : 0 ≤ basicAccept k (rootRadius k) F := by
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  have ht := (mul_le_mul_of_nonneg_right
    (share_lower E₀ (rootRadius k) (narrowPrecision k)) hn).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  unfold boxSlack
  linarith only [h,ht]

theorem density_not {α : Type} [Fintype α] [Nonempty α] (F : α → Bool) :
    density (fun x ↦ !(F x)) + density F = 1 := by
  unfold density
  rw [← Finset.expect_add_distrib]
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := α)) (1:ℝ))
  apply Finset.expect_congr rfl
  intro x _
  cases hx : F x <;> simp [flag,hx]

theorem basic_not (F : System k → Bool) (b : ℕ) :
    basicAccept k b (fun x ↦ !(F x)) + basicAccept k b F = 1 := by
  unfold basicAccept
  rw [← Finset.expect_add_distrib]
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (1:ℝ))
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_add_distrib]
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ))
  apply Finset.expect_congr rfl
  intro A _
  exact density_not (fun x ↦ F
    (basicRows k A s (fun j ↦ (integerBox k b x j : T))))

theorem basic_pseudorandom (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) →
        |basicAccept i (rootRadius i) F - density F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := basic_accept_upper hl (J+1)
  refine ⟨_,negligible_ofReal_add hε box_slack_small,?_⟩
  filter_upwards [eventually_ge_atTop 3] with i hi'
  intro F hf
  have hp : Builds (systemWires i) {F} ((J+1).eval i) :=
    hf.budget (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _)
  have hn : Builds (systemWires i) {fun x ↦ !(F x)} ((J+1).eval i) := by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hf (Builds.constant _ false) (fun x _ ↦ !x)
  have hu := basic_bound i _ _ (h i hi' (rootRadius i) F hp)
  have ht := basic_bound i _ _ (h i hi' (rootRadius i) _ hn)
  exact abs_le.mpr ⟨by linarith only [ht,basic_not i F (rootRadius i),density_not F],
    by linarith only [hu]⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
