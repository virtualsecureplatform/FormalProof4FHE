import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageSecurity

/-! # Probe all exterior output bits on a prescribed list of shifts -/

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


noncomputable def encodeBits : Secret k ↪ (Word) where
  toFun s := fun j ↦ if s j then 1 else 0
  inj' := by
    intro s t h
    funext j
    have he := congrFun h j
    cases hs : s j <;> cases ht : t j <;> simp [hs,ht] at he ⊢

noncomputable def response (g : (Tr) → Secret k) (a : Layout k n)
    (X : Tr) (z : Fin n → Z) :=
  encodeBits k (maskOff k a.U (g (move k a (-z) X)))

noncomputable def probes (g : (Tr) → Secret k) (a : Layout k n)
    (L : Fin m → Fin n → Z) (X : Tr) : Mat :=
  Matrix.of fun j l ↦ response k g a X (L l) j

theorem probe_entries (hk : 1 ≤ k) (J : Polynomial ℕ) (g : (Tr) → Secret k)
    (hg : ∀ o, Builds (Src) {fun Y ↦ g Y o} (J.eval k))
    (a : Layout k n) (L : Fin m → Fin n → Z) :
    Eigen.Entries (Src) (probes k g a L) ((planBudget 0 + J).eval k) := by
  intro j l
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  let Y : Rows := fun r ↦ (displacement k a (-(L l)) r,0)
  have he : move k (u := carryMod k) a (-(L l)) = changeUpper k (fun _ ↦ Y) := by
    funext X
    simp [move,changeUpper,Y]
  have hb (s : Secret k) : Eigen.flag (encodeBits k s j) = s j := by
    change Eigen.flag (if s j then 1 else 0) = s j
    cases s j <;> decide
  unfold Eigen.Bit
  simp only [probes,Matrix.of_apply,response,hb,maskOff]
  by_cases h : j ∈ a.U
  · simp only [ite_eq_left h]
    exact (Builds.constant _ false).budget (Nat.zero_le _)
  simp only [ite_eq_right h,he]
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton,Function.comp_def] using!
    (plan_gates k _ hr (u := carryMod k) (fun _ ↦ Y) 0
      (by rw [Polynomial.eval_zero]; exact flat_plan k _ _ _)).series
        ((hg j).subst (changeUpper k (fun _ ↦ Y)))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
