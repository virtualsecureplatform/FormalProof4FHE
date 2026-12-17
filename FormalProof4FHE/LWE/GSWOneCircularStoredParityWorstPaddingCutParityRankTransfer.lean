import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankGates

/-! # Averaging the comparison with an independent exterior label -/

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

noncomputable def profile (g : (Tr) → Secret k) (U : Finset (Fin N)) (Y : Tr) :=
  cubeOutput k g (canonical k U) (adjusted k U (g Y) Y)

noncomputable def missingRate (g : (Tr) → Secret k) (U : Finset (Fin N)) :=
  actual k (fun _ Y ↦ flag (deficient k U (profile k g U Y)))

noncomputable def rareRate (g : (Tr) → Secret k) (U : Finset (Fin N)) (a : ℕ) :=
  actual k (fun _ Y ↦ flag (rareAt k (profile k g U Y) (maskOff k U (g Y)) a))

theorem actual_swap {I : Type} [Fintype I] (F : I → Input) :
    (𝔼 r, actual k (F r)) = actual k (fun s Y ↦ 𝔼 r, F r s Y) := by
  unfold actual
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]

theorem actual_mono_pair (F G : Input) (h : ∀ s Y, F s Y ≤ G s Y) :
    actual k F ≤ actual k G := by
  unfold actual
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro x _
  exact h _ _

theorem fresh_half (g : (Tr) → Secret k) (v : Voter k n)
    (L : Fin m → Prediction.Bits v.U.card)
    (hv : v.G = membership k g (canonical k v.U) L) :
    (𝔼 r, replaceLabel k g v r) + missingRate k g v.U / 2 ≤ 1 := by
  let F := fun (r : Secret k) (_ : Secret k) (Y : Tr) ↦
    signal k v (permuteOuter k v.U r (g Y)) Y
  have hh (s : Secret k) (Y : Tr) : (𝔼 r, F r s Y) +
      flag (deficient k v.U (profile k g v.U Y)) / 2 ≤ 1 := by
    have hx (r t : Secret k) := exterior_offset k (canonical k v.U)
      (permuteOuter k v.U r) (permute_valid k v.U r) t
    simp only [F,signal,ballot,hv,hx]
    exact half_missing k v.U (profile k g v.U Y) L (g Y)
  change (𝔼 r, actual k (F r)) + _ ≤ _
  rw [actual_swap]
  simpa only [missingRate,actual,div_eq_mul_inv,Finset.expect_add_distrib,
    ← Finset.expect_mul,Finset.expect_const Finset.univ_nonempty] using
    actual_mono_pair k _ _ hh

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
