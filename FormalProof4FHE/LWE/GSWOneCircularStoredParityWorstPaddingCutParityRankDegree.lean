import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankSecurity

/-! # A degree bound on responses rules out rare parities -/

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

def lowProfile (g : (Tr) → Secret k) (U : Finset (Fin N)) (Y : Tr) (d : ℕ) :=
  ∀ j, Degree.Low d (fun z ↦ profile k g U Y z j)

noncomputable def highRate (g : (Tr) → Secret k) (U : Finset (Fin N)) (d : ℕ) :=
  actual k (fun _ Y ↦ flag (¬ lowProfile k g U Y d))

theorem rare_high (g : (Tr) → Secret k) (U : Finset (Fin N)) (a d : ℕ) (hd : 2^d ≤ a) :
    rareRate k g U a ≤ highRate k g U d := by
  apply actual_mono_pair
  intro s Y
  have hm : rareAt k (profile k g U Y) (maskOff k U (g Y)) a → ¬ lowProfile k g U Y d := by
    rintro ⟨u,hu,hs⟩ hl
    obtain ⟨z,hz⟩ := cube_self k g U Y
    change profile k g U Y z = _ at hz
    rw [← hz] at hu
    apply hs.not_ge
    refine (Degree.support d _ (ProbeSpan.parity_low (profile k g U Y) u d hl) z hu).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (ProbeSpan.mass_bounds _).1
  unfold flag
  split
  · rename_i h
    rw [ite_eq_left (hm h)]
  split <;> norm_num

theorem degree_gap (hl : Hard dimension) (J A : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun Y ↦ g Y o} (J.eval i)) →
        ∀ U : Finset (Fin (dimension i)), U.card = hiddenSize i →
        ∀ d : ℕ, 2^d ≤ A.eval i →
          missingRate i g U / 2 ≤ highRate i g U d +
            2 * coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := parity_gap hl J A
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi g hg U hu d hd
  exact (hi g hg U hu).trans (add_le_add (add_le_add (rare_high i g U _ d hd) le_rfl) le_rfl)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
