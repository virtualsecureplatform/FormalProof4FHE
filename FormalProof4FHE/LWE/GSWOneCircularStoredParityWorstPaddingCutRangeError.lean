import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRangeCount

/-! # Errors of approximate recognition with the exterior answer supplied -/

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



noncomputable def missed (g : (Tr) → Secret k) (v : Voter k n) :=
  actual k (fun s Y ↦
    let t := maskOff k v.U s
    let X := adjusted k v.U s Y
    flag (attainable k g v.U t X = true ∧ v.G t X = false))

noncomputable def spurious (g : (Tr) → Secret k) (v : Voter k n) :=
  outerDensity k v.U (fun t X ↦ v.G t X && !(attainable k g v.U t X))

noncomputable def recognitionGap (g : (Tr) → Secret k) (v : Voter k n) :=
  1 - missed k g v - spurious k g v

theorem true_coverage (g : (Tr) → Secret k) (v : Voter k n) :
    1 ≤ coarseLoss k (coarseUnit k) g (rootRadius k) + missed k g v +
      actual k (signal k v) := by
  have h (s : Secret k) (Y : Tr) : 1 ≤ flag (g Y ≠ s) +
      flag (attainable k g v.U (maskOff k v.U s) (adjusted k v.U s Y) = true ∧
        v.G (maskOff k v.U s) (adjusted k v.U s Y) = false) + signal k v s Y := by
    change _ ≤ _ + _ + flag (v.G (maskOff k v.U s) (adjusted k v.U s Y) = true)
    by_cases he : g Y = s
    · subst s
      have ht : attainable k g v.U (maskOff k v.U (g Y)) (adjusted k v.U (g Y) Y) = true :=
        decide_eq_true (cube_self k g v.U Y)
      cases hv : v.G (maskOff k v.U (g Y)) (adjusted k v.U (g Y) Y) <;> simp [flag,ht]
    rw [show flag (g Y ≠ s) = 1 by simp [flag,he]]
    unfold flag
    split <;> split <;> norm_num
  simpa only [actual,missed,coarseLoss,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] using actual_mono_pair k _ _ h

theorem false_coverage (g : (Tr) → Secret k) (v : Voter k n) :
    outerDensity k v.U v.G ≤ spurious k g v + outerDensity k v.U (attainable k g v.U) := by
  simp only [spurious,outerDensity,density,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro X _
  cases hv : v.G (maskOff k v.U s) X <;>
    cases ht : attainable k g v.U (maskOff k v.U s) X <;> simp [flag]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
