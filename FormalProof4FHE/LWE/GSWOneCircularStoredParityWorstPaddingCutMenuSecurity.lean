import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMenuWeight

/-! # Binary LWE bounds genuine acceptance for tests covered by a short list -/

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


theorem menu_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ m (a : Layout i m) (C : Finset (Fin m → ZMod (radixSize i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        a.U.card = hiddenSize i → Covers i a C f →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        1 - genuineReject i f (coarseUnit i) (rootRadius i) ≤ C.card * (density f + ε i) := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi m a C f hu hc hg
  refine (cover_bound i a C f hc _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z _
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using!
    hi a.U (fun t _ ↦ table i a z t) (fun _ ↦ f) hu
      (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hg)

theorem balanced_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ m (a : Layout i m) (S : Finset ↥a.U)
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        a.U.card = hiddenSize i → Balanced i a S f →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        1 - genuineReject i f (coarseUnit i) (rootRadius i) ≤
          (S.card + 1 : ℝ) * (density f + ε i) := by
  obtain ⟨ε,hε,h⟩ := menu_upper hl J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi m a S f hu hb hg
  obtain ⟨C,hc,ht⟩ := balanced_cover i a S f hb
  refine (hi m a C f hu ht hg).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ?_)
  have he := hi m a {0} (fun _ ↦ false) hu
    (by intro s X hx; contradiction) ((Builds.constant _ false).budget (Nat.zero_le _))
  simp [density,flag,genuineReject] at he
  refine add_nonneg ?_ he
  unfold density
  apply Finset.expect_nonneg
  intro X _
  unfold flag
  split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
