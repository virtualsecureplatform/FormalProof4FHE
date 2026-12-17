import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageSpan

/-! # Interpolation from zero and unit probes for an affine response on the Boolean cube -/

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


def liftBits (t : Fin n → Bin) : Fin n → Z := fun j ↦ if t j = 0 then 0 else 1

noncomputable def anchors (n : ℕ) : Fin (n+1) → Fin n → Z :=
  Fin.cons (liftBits k 0) (fun i ↦ liftBits k (Pi.single i 1))

def affineResponse (g : (Tr) → Secret k) (a : Layout k n) (X : Tr) :=
  ∃ (c : Word) (B : Matrix (Fin N) (Fin n) Bin),
    ∀ t, response k g a X (liftBits k t) = c + B *ᵥ t

theorem offset_bits (a : Layout k n) (s : Secret k) :
    ∃ t, liftBits k t = secretOffset k a s := by
  refine ⟨fun j ↦ if secretOffset k a s j = 0 then 0 else 1,?_⟩
  funext j
  by_cases h : ∃ i, a.slot i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [liftBits,offset_on]
    cases s i.val <;> simp
    exact Eq.symm
  simp [liftBits,secretOffset,Function.extend,h]

theorem interpolates (g : (Tr) → Secret k) (a : Layout k n) (X : Tr)
    (h : affineResponse k g a X) (t : Fin n → Bin) :
    ∃ x, probes k g a (anchors k n) X *ᵥ x = response k g a X (liftBits k t) := by
  obtain ⟨c,B,hB⟩ := h
  refine ⟨Fin.cons (1 - ∑ j, t j) t,?_⟩
  funext i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,probes,Matrix.of_apply,anchors,
    Fin.cons_zero,Fin.cons_succ,hB,Pi.add_apply,Matrix.mulVec_zero,Pi.zero_apply,add_zero,
    Matrix.mulVec_single_one,Matrix.col_apply]
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem affine_covered (g : (Tr) → Secret k) (U : Finset (Fin N)) (Y : Tr)
    (h : affineResponse k g (canonical k U) (adjusted k U (g Y) Y)) :
    coveredBy k g U (anchors k U.card) Y := by
  obtain ⟨t,ht⟩ := offset_bits k (canonical k U) (g Y)
  have he := interpolates k g _ _ h t
  rw [ht,response_self] at he
  exact he

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
