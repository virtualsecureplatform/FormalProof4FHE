import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankTransfer

/-! # Sampled span tests on genuine inputs -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur

open ProbeSpan (form plus)

theorem sample_lower (g : (Tr) → Secret k) (U : Finset (Fin N)) (a : ℕ) :
    1 ≤ (𝔼 L : Fin (a*(N+k)) → Prediction.Bits U.card,
      plug k g U (membership k g (canonical k U) L)) + rareRate k g U a + (1/2:ℝ)^k := by
  let F := fun (L : Fin (a*(N+k)) → Prediction.Bits U.card) (_ : Secret k) (Y : Tr) ↦
    flag (ProbeSpan.member (profile k g U Y ∘ L) (maskOff k U (g Y)) = true)
  have hh (_ : Secret k) (Y : Tr) : 1 ≤ (𝔼 L, F L (g Y) Y) +
      flag (rareAt k (profile k g U Y) (maskOff k U (g Y)) a) + (1/2:ℝ)^k :=
    sampled_hit k _ _ _
  change 1 ≤ (𝔼 L, actual k (F L)) + _ + _
  rw [actual_swap]
  simpa only [rareRate,actual,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] using actual_mono_pair k _ _ hh

theorem sample_upper (hl : Hard dimension) (J B : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun Y ↦ g Y o} (J.eval i)) →
        ∀ U : Finset (Fin (dimension i)), U.card = hiddenSize i →
        ∀ L : Fin (B.eval i) → Prediction.Bits U.card,
          plug i g U (membership i g (canonical i U) L) + missingRate i g U / 2 ≤
          1 + 2 * coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := plug_compare hl (rectCost J B)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi hi1
  intro g hg U hu L
  let v : Voter i ((rectCost J B).eval i) :=
    ⟨U,_,hu,membership_build i hi1 J B g hg (canonical i U) L⟩
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun r _ ↦ hi g v r)
  simp only [Finset.expect_const Finset.univ_nonempty,Finset.expect_add_distrib] at ht
  change plug i g v.U v.G + missingRate i g v.U / 2 ≤ _
  linarith only [ht,fresh_half i g v L rfl]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
