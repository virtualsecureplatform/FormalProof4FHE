import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferApplication

/-! # Substitute the output of any decoder for the true secret in a shifted test -/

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


noncomputable def adjusted (U : Finset (Fin N)) (s : Secret k) (Y : Tr) :=
  move k (canonical k U) (secretOffset k (canonical k U) s) Y

noncomputable def plug (g : (Tr) → Secret k) (U : Finset (Fin N))
    (G : Secret k → (Tr) → Bool) :=
  actual k (fun _ Y ↦ flag (G (maskOff k U (g Y)) (adjusted k U (g Y) Y) = true))

theorem plug_le (g : (Tr) → Secret k) (v : Voter k n) :
    plug k g v.U v.G ≤ coarseLoss k (coarseUnit k) g (rootRadius k) + actual k (signal k v) := by
  simp only [plug,actual,coarseLoss,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro x _
  have h (Y : Tr) : flag (v.G (maskOff k v.U (g Y)) (adjusted k v.U (g Y) Y) = true) ≤
      flag (g Y ≠ s) + signal k v s Y := by
    by_cases he : g Y = s
    · rw [he]
      rw [show flag (s ≠ s) = 0 by simp [flag],zero_add]
      exact le_rfl
    rw [show flag (g Y ≠ s) = 1 by simp [flag,he]]
    simp only [signal,ballot,flag]
    split <;> split <;> norm_num
  exact h _

theorem plug_upper (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i)
        (v : Voter i (K.eval i)),
        plug i g v.U v.G ≤ coarseLoss i (coarseUnit i) g (rootRadius i) +
          (outerDensity i v.U v.G + ε i) := by
  obtain ⟨ε,hε,h⟩ := signal_upper hl K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi g v
  exact (plug_le i g v).trans (add_le_add le_rfl
    (hi v (Equiv.refl _) ⟨fun _ _ _ ↦ rfl,fun _ ↦ rfl⟩))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
