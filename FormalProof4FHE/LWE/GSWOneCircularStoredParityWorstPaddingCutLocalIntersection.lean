import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLocalImplication

/-! # Uniform mass of the intersection of checks with separately omitted blocks -/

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


noncomputable def allChecks (U : Fin n → Finset (Fin N))
    (G : Fin n → Secret k → (PairRows) → Bool) (s : Secret k) (X : PairRows) :=
  decide (∀ j, G j (maskOff k (U j) s) X = true)

noncomputable def jointMass (U : Fin n → Finset (Fin N))
    (G : Fin n → Secret k → (PairRows) → Bool) :=
  𝔼 s, density (allChecks k U G s)

theorem joint_lower (U : Fin n → Finset (Fin N))
    (G : Fin n → Secret k → (PairRows) → Bool) :
    1 - jointMass k U G ≤ ∑ j, (1 - outerDensity k (U j) (G j)) := by
  have e {α : Type} [Fintype α] [Nonempty α] (F : α → ℝ) :
      1 - (𝔼 x, F x) = 𝔼 x, (1 - F x) := by
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  simp only [jointMass,outerDensity,density,e,← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro X _
  let c := fun j ↦ 1 - flag (G j (maskOff k (U j) s) X = true)
  have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ c j := by
    unfold c flag
    split <;> norm_num
  by_cases h : ∀ j, G j (maskOff k (U j) s) X = true
  · simp only [allChecks,decide_eq_true h,flag,ite_true,sub_self]
    exact Finset.sum_nonneg hn
  push Not at h
  obtain ⟨j,hj⟩ := h
  refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ j))
  simp [c,hj,flag]
  split <;> norm_num

theorem conjunction_mass (f : (PairRows) → Bool) (U : Fin n → Finset (Fin N))
    (G : Fin n → Secret k → (PairRows) → Bool)
    (h : ∀ s X, candidateTest k f s X = allChecks k U G s X) :
    jointMass k U G = density f := by
  unfold jointMass
  have he (s : Secret k) : allChecks k U G s = candidateTest k f s :=
    funext fun X ↦ (h s X).symm
  simp only [he,shift_density,Finset.expect_const Finset.univ_nonempty]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
