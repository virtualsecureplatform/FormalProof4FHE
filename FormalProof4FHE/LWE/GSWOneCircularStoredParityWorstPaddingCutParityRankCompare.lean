import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageConsequence
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanVariation

/-! # A fresh exterior string on the decoder-adjusted sample -/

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

def permuteOuter (U : Finset (Fin N)) (r : Secret k) : Equiv.Perm (Secret k) :=
  let F := fun s : Secret k ↦ plus s (maskOff k U r)
  have h : Function.Involutive F := by
    intro s
    funext i
    simp [F,plus]
  ⟨F,F,h,h⟩

theorem permute_valid (U : Finset (Fin N)) (r : Secret k) :
    Exterior k U (permuteOuter k U r) := by
  constructor
  · intro s i hi
    simp [permuteOuter,plus,maskOff,hi]
  intro s
  funext i
  by_cases hi : i ∈ U <;> simp [permuteOuter,plus,maskOff,hi]

noncomputable def replaceLabel (g : (Tr) → Secret k) (v : Voter k n) (r : Secret k) :=
  actual k (fun _ Y ↦ signal k v (permuteOuter k v.U r (g Y)) Y)

theorem replace_compare (g : (Tr) → Secret k) (v : Voter k n) (r : Secret k) :
    actual k (fun s ↦ signal k v (permuteOuter k v.U r s)) ≤
      coarseLoss k (coarseUnit k) g (rootRadius k) + replaceLabel k g v r := by
  simp only [replaceLabel,actual,coarseLoss,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro x _
  have h (Y : Tr) : signal k v (permuteOuter k v.U r s) Y ≤
      flag (g Y ≠ s) + signal k v (permuteOuter k v.U r (g Y)) Y := by
    by_cases he : g Y = s
    · rw [he,show flag (s ≠ s) = 0 by simp [flag],zero_add]
    rw [show flag (g Y ≠ s) = 1 by simp [flag,he]]
    simp only [signal,ballot,flag]
    split <;> split <;> norm_num
  exact h _

theorem plug_compare (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i)
        (v : Voter i (K.eval i)) r,
        plug i g v.U v.G ≤ replaceLabel i g v r +
          2 * coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := signal_gap hl K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi g v r
  linarith only [plug_le i g v,hi v _ (permute_valid i v.U r),replace_compare i g v r]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
