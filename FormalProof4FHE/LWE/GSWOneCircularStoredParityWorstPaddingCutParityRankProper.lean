import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankFamily

/-! # A missing parity excludes half of all translated exterior labels -/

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

theorem form_member (A : Fin m → Secret k) (y u : Secret k)
    (h : ∀ j, form u (A j) = false) (hy : ProbeSpan.member A y = true) :
    form u y = false := by
  simp only [ProbeSpan.member,decide_eq_true_eq] at hy
  obtain ⟨c,rfl⟩ := hy
  rw [ProbeSpan.form_encode]
  simp only [h]
  exact ProbeSpan.form_zero c

theorem half_missing (U : Finset (Fin N)) (F : Prediction.Bits n → Secret k)
    (L : Fin m → Prediction.Bits n) (s : Secret k) :
    (𝔼 r, flag (ProbeSpan.member (F ∘ L) (maskOff k U (permuteOuter k U r s)) = true)) +
      flag (deficient k U F) / 2 ≤ 1 := by
  let hit := fun r ↦ ProbeSpan.member (F ∘ L) (maskOff k U (permuteOuter k U r s))
  by_cases hd : deficient k U F
  · rw [show flag (deficient k U F) = 1 by simp [flag,hd]]
    obtain ⟨u,b,hb,hu⟩ := hd
    let e := permuteOuter k U b
    have hh (r : Secret k) : flag (hit r = true) + flag (hit (e r) = true) ≤ 1 := by
      have he : maskOff k U (permuteOuter k U (e r) s) =
          plus (maskOff k U (permuteOuter k U r s)) (maskOff k U b) := by
        funext i
        by_cases hi : i ∈ U <;> simp [e,permuteOuter,plus,maskOff,hi]
      have hp (r : Secret k) (h : hit r = true) :=
        form_member k (F ∘ L) _ u (fun j ↦ hu (L j)) h
      unfold flag
      split <;> split <;> try norm_num
      rename_i hr ht
      have hw := hp _ ht
      rw [he,ProbeSpan.form_add,hb,hp _ hr] at hw
      contradiction
    have hm := Finset.expect_le_expect (s := Finset.univ) (fun r _ ↦ hh r)
    have hq : (𝔼 r, flag (hit r = true)) = 𝔼 r, flag (hit (e r) = true) :=
      (Fintype.expect_equiv e _ _ (fun _ ↦ rfl)).symm
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,← hq] at hm
    change (𝔼 r, flag (hit r = true)) + 1/2 ≤ 1
    linarith
  rw [show flag (deficient k U F) = 0 by simp [flag,hd],zero_div,add_zero]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  unfold flag
  split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
