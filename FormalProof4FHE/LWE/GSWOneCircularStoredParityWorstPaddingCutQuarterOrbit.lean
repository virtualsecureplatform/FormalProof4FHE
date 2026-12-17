import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterBound

/-! # Correlated choices of exceptional corners using one coin per vertex -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

def couple (S : Edges) (r : Tape) (w : Secret k) : Tape :=
  fun j ↦ if j ∈ S then r j else (w j.val.1,w j.val.2)

theorem couple_coins (S : Edges) (r : Tape) (w s : Secret k) :
    couple k S (coins k r s) (Blur.Binary.flip k s w) = coins k (couple k S r w) s := by
  funext j
  by_cases hj : j ∈ S <;> simp [couple,hj,coins,twist,Blur.Binary.flip]

def forced (S K : Edges) (h : Pattern) (w : Secret k) : Pattern :=
  fun j ↦ if j ∈ K ∧ j ∉ S then decide ((w j.val.1,w j.val.2) = (false,false)) else h j

theorem agree (S K : Edges) (r : Tape) (w : Secret k) (h : Pattern) :
    sample k S (forced k S K h w) r =
      sample k (S ∪ K) h (couple k S r w) := by
  funext j
  by_cases hj : j ∈ S <;> by_cases hk : j ∈ K <;> simp [sample,forced,couple,hj,hk]

noncomputable def shared (f : (PairRows) → Bool) (d b : ℕ) (S K : Edges) (h : Pattern) :=
  𝔼 w, rate k f d b S (forced k S K h w)

theorem joint_law (U : Vertices) (S K : Edges) (hs : clique k U ⊆ S ∪ K)
    (f : (PairRows) → Bool) (d b : ℕ) (h : Pattern) :
    shared k f d b S K h =
      𝔼 w, 𝔼 r, outerCoarse k U (fun t _ ↦ rowTable k U h (couple k S r w) (S ∪ K) t)
        (fun _ ↦ f) d b := by
  simp only [shared,rate,agree,value,outerCoarse]
  conv_lhs =>
    arg 2; ext w; rw [Finset.expect_comm]
  conv_rhs =>
    arg 2; ext w; rw [Finset.expect_comm]
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  conv_lhs => arg 2; ext w; rw [Finset.expect_comm]
  conv_rhs => arg 2; ext w; rw [Finset.expect_comm]
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  symm
  apply Fintype.expect_equiv (Blur.Binary.flip k s)
  intro w
  apply Fintype.expect_equiv (invert k s).toPerm
  intro r
  simp only [Function.Involutive.coe_toPerm,couple_coins,affine k U h _ _ hs]

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
