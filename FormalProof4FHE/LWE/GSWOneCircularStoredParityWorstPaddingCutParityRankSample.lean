import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankProper

/-! # Random shifts detect every sufficiently frequent parity simultaneously -/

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

theorem sampled_hit (F : Prediction.Bits n → Secret k) (y : Secret k) (a : ℕ) :
    1 ≤ (𝔼 L : Fin (a*(N+k)) → Prediction.Bits n,
      flag (ProbeSpan.member (F ∘ L) y = true)) + flag (rareAt k F y a) + (1/2:ℝ)^k := by
  by_cases hr : rareAt k F y a
  · have hn : 0 ≤ 𝔼 L : Fin (a*(N+k)) → Prediction.Bits n,
        flag (ProbeSpan.member (F ∘ L) y = true) :=
      Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
    rw [show flag (rareAt k F y a) = 1 by simp [flag,hr]]
    linarith only [hn,show 0 ≤ (1/2:ℝ)^k by positivity]
  rw [show flag (rareAt k F y a) = 0 by simp [flag,hr],add_zero]
  unfold rareAt at hr
  push Not at hr
  let P := Finset.univ.filter (fun u ↦ form u y = true)
  let q := fun (u : Secret k) z ↦ form u (F z)
  have hm (L : Fin (a*(N+k)) → Prediction.Bits n) :
      1 - flag (ProbeSpan.member (F ∘ L) y = true) ≤ ∑ u ∈ P, ProbeSpan.avoid (q u) L := by
    have hp (u) (_ : u ∈ P) : 0 ≤ ProbeSpan.avoid (q u) L := by
      unfold ProbeSpan.avoid
      split <;> norm_num
    cases he : ProbeSpan.member (F ∘ L) y
    · obtain ⟨u,hu,hv⟩ := ProbeSpan.separator _ _ he
      refine le_trans ?_ (Finset.single_le_sum hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))
      have ht : ∀ i, q u (L i) = false := hv
      simp [flag,ProbeSpan.avoid,ht]
    simpa [flag] using Finset.sum_nonneg hp
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun L _ ↦ hm L)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_sum_comm] at hh
  have hq := hh.trans (Finset.sum_le_sum fun u hu ↦
    ProbeSpan.rare_miss (q u) a (N+k) (hr u (Finset.mem_filter.mp hu).2))
  rw [Finset.sum_const,nsmul_eq_mul] at hq
  have hp : (P.card : ℝ) ≤ 2^N := by
    have h : P.card ≤ 2^N := by
      simpa [Secret,Prediction.Bits] using Finset.card_le_univ P
    exact_mod_cast h
  have hc : (P.card : ℝ)*(1/2:ℝ)^(N+k) ≤ (1/2:ℝ)^k := by
    rw [pow_add,← mul_assoc,div_pow,one_pow,← div_eq_mul_one_div]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hp)
  linarith only [hq,hc]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
