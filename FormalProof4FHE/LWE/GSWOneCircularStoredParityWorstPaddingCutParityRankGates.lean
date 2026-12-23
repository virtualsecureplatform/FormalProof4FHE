import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankSample

/-! # Circuit size for membership in a sampled span -/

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

noncomputable def rectCost (J B : Polynomial ℕ) :=
  let a := planBudget 0 + J
  let r := size
  let c := B
  let u := (0+r*(0+0+1+1)+1) + (0+c*(0+0+1+1)+1) + 1
  let v := 0+r*(c*(0+0+1+1)+0+1+1)+1
  let inv := c*r*(0+(v+u+1)+1)
  let cost := r*c*a+r*c*inv
  let sol := r*(cost+(0+a+1)+1+1)
  r*((c*(a+sol+1+1)+(0+a+1)+1)+1)

theorem membership_build (hk : 1 ≤ k) (J B : Polynomial ℕ) (g : (Tr) → Secret k)
    (hg : ∀ o, Builds (Src) {fun Y ↦ g Y o} (J.eval k))
    (a : Layout k n) (L : Fin (B.eval k) → Prediction.Bits n) (s : Secret k) :
    Builds (Src) {membership k g a L s} ((rectCost J B).eval k) := by
  let M := probes k g a (fun j ↦ boolShift k (L j))
  have he : membership k g a L s = spaceTest k (encodeBits k) M (fun _ ↦ 0) s := by
    funext X
    exact (binary_member k (M X) (cubeOutput k g a X ∘ L) (fun _ _ ↦ rfl) s).symm
  rw [he]
  have hb := space_build k (encodeBits k) M (fun _ ↦ 0)
    (probe_entries k hk J g hg a (fun j ↦ boolShift k (L j)))
    (fun _ ↦ (Eigen.bit_const _ 0).budget (Nat.zero_le _)) s
  simpa only [rectCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
    Polynomial.eval_one,size_eq,membershipCost,Eigen.invCost,Eigen.repairCost] using hb

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
