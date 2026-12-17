import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricObstruction

/-! # Many small public translations have low conditional acceptance -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

def inexpensive (S : Edges) (r : Tape) := total k (path k S r) < budget S.card

noncomputable def concentration (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) (τ : ℝ) :=
  𝔼 r : Tape, flag (inexpensive k S r ∧ value k f d b (embed k (path k S r)) ≤ τ)

theorem lower (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) (τ : ℝ) (ht : 0 < τ) :
    3/4 ≤ concentration k f d b S τ + rate k f d b S 0 / τ := by
  have hb : 0 < (budget S.card:ℝ) := by unfold budget; positivity
  have hm := average k S
  have ha : (𝔼 r : Tape, (total k (path k S r) : ℝ) / (budget S.card:ℝ)) ≤ 1/4 := by
    rw [← Finset.expect_div,div_le_iff₀ hb]
    linarith only [hm]
  have he : 1 ≤ concentration k f d b S τ + rate k f d b S 0 / τ +
      (𝔼 r : Tape, (total k (path k S r) : ℝ) / (budget S.card:ℝ)) := by
    rw [concentration,rate,Finset.expect_div,← Finset.expect_add_distrib,← Finset.expect_add_distrib]
    apply Finset.le_expect Finset.univ_nonempty
    intro r _
    have hp := div_nonneg (positive k f d b (noise k S 0 r)) ht.le
    have hn := div_nonneg (Nat.cast_nonneg (α := ℝ) (total k (path k S r))) hb.le
    by_cases h : inexpensive k S r
    · rw [exact_path k S r h]
      by_cases hh : value k f d b (noise k S 0 r) ≤ τ
      · rw [flag,ite_eq_left (And.intro h hh)]
        linarith
      have hv := (one_le_div ht).mpr (le_of_not_ge hh)
      rw [flag,ite_eq_right (fun he ↦ hh he.2)]
      linarith
    have hx : budget S.card ≤ total k (path k S r) := not_lt.mp h
    have hv := (one_le_div hb).mpr (Nat.cast_le.mpr hx)
    rw [flag,ite_eq_right (fun he ↦ h he.1)]
    linarith
  linarith only [he,ha]

theorem cheap (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (S : Finset (Edge i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool) (τ : ℝ),
        U.card = Amplify.dim i → clique i U ⊆ S →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        0 < τ → 3/4 - (density f + ε i)/τ ≤ concentration i f (coarseUnit i) (rootRadius i) S τ := by
  obtain ⟨ε,hε,h⟩ := upper hl J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U S f τ hu hs hf ht
  exact sub_le_iff_le_add.mpr ((lower i f _ _ S τ ht).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (hi' U S 0 f hu hs hf) ht.le)))

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
