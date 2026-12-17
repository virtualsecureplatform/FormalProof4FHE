import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchGame

/-! # Binary LWE controls the acceptance of an independent candidate -/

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

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


noncomputable def wrong (a : Layout k m) (f : (Tr) → Bool) :=
  𝔼 x, 𝔼 y, flag (probe k a f (coarseUnit k) (rootRadius k) x y = true)

noncomputable def errors (a : Layout k m) (f : (Tr) → Bool) (b : ℕ) :=
  mismatch b (probe k a f (coarseUnit k) (rootRadius k))

theorem wrong_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ m (a : Layout i m)
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        a.U.card = hiddenSize i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        wrong i a f ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi m a f hu hg
  unfold wrong
  rw [Finset.expect_comm]
  refine le_trans ?_ (Finset.expect_const (s := Finset.univ)
    (ι := Draw i (carryMod i) (rootRadius i)) Finset.univ_nonempty _).le
  apply Finset.expect_le_expect
  intro y _
  rw [crossed]
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using!
    hi a.U (fun t _ ↦ table i a (-secretOffset i a y.2.1) t) (fun _ ↦ f) hu
      (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hg)

theorem wrong_not (a : Layout k m) (f : (Tr) → Bool) :
    wrong k a (fun X ↦ !(f X)) + wrong k a f = 1 := by
  have h (p : Bool) : flag ((!p) = true) + flag (p = true) = 1 := by
    cases p <;> simp [flag]
  simp only [wrong,probe,← Finset.expect_add_distrib,h,Finset.expect_const Finset.univ_nonempty]

theorem wrong_close (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ m (a : Layout i m)
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        a.U.card = hiddenSize i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |wrong i a f - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := wrong_upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi m a f hu hg
  have ht := hi m a f hu (hg.budget (by rw [Polynomial.eval_add]; omega))
  have hn := hi m a (fun X ↦ !(f X)) hu (by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hg (Builds.constant _ false) (fun x _ ↦ !x))
  exact abs_le.mpr ⟨by linarith only [hn,wrong_not i a f,density_not f],by linarith only [ht]⟩

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
