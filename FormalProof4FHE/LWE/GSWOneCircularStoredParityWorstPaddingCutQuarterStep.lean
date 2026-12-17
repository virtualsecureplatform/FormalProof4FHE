import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterCover

/-! # Exact cost of independently randomizing one additional high body -/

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

def one (j : Edge k) : Pattern := fun i ↦ decide (i = j)

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

noncomputable def drop (S : Edges) (j : Edge k) :=
  noisy k f d b S - rate k f d b S (one k j)

theorem single (S : Edges) (j : Edge k) (hj : j ∉ S) (r : Tape) (a : Bool × Bool) :
    sample k (insert j S) (fun _ ↦ false) (Function.update r j a) =
      if a = (false,false) then sample k S (one k j) r else sample k S (fun _ ↦ false) r := by
  funext l
  by_cases hl : l = j
  · subst l
    by_cases ha : a = (false,false) <;> simp [sample,one,hj,ha]
  by_cases ha : a = (false,false) <;> simp [sample,one,ha,hl]

theorem step (S : Edges) (j : Edge k) (hj : j ∉ S) :
    drop k f d b S j = 4 * (noisy k f d b S - noisy k f d b (insert j S)) := by
  let g := fun r ↦ value k f d b (sample k (insert j S) (fun _ ↦ false) r)
  have he (r : Tape) : (𝔼 a, g (Function.update r j a)) =
      (3 * value k f d b (sample k S (fun _ ↦ false) r) +
        value k f d b (sample k S (one k j) r)) / 4 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,g,single k S j hj,Fintype.card_prod,Fintype.card_bool]
    norm_num
    ring
  have ht := slope_resample g j
  simp only [he,← Finset.expect_div,Finset.expect_add_distrib,← Finset.mul_expect] at ht
  unfold drop noisy rate
  unfold g at ht
  linarith only [ht]

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
