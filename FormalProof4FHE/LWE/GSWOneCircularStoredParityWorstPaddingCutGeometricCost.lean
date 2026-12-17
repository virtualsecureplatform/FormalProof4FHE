import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricSecurity

/-! # Expected cost and exact tail of a truncated geometric walk -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

def steps (l n : ℕ) (x : Fin n → Bool) := 2 ^ min l (run n x) - 1

theorem step_mean (l n : ℕ) :
    (𝔼 x : Fin n → Bool, (steps l n x : ℝ)) = (min l n : ℕ) / (2:ℝ) := by
  induction n generalizing l with
  | zero => simp [steps,run]
  | succ n ih =>
    cases l with
    | zero => simp [steps]
    | succ l =>
      let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
      let F := fun x : Fin (n+1) → Bool ↦ (steps (l+1) (n+1) x : ℝ)
      change (𝔼 x, F x) = _
      rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl),
        ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
      have h (x : Fin n → Bool) :
          (𝔼 b : Bool, F (e (b,x))) = (steps l n x : ℝ) + 1/2 := by
        rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
        have he : steps (l+1) (n+1) (e (true,x)) = 2 * steps l n x + 1 := by
          change steps (l+1) (n+1) (Fin.cons true x) = _
          simp only [steps,run,Fin.cons_zero,Fin.tail_cons,ite_true,min_add_add_right,pow_succ]
          have hp : 0 < 2 ^ min l (run n x) := by positivity
          omega
        have hz : steps (l+1) (n+1) (e (false,x)) = 0 := by
          change steps (l+1) (n+1) (Fin.cons false x) = _
          simp [steps,run]
        simp only [F,he,hz,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
        ring
      simp only [h,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
        ih,min_add_add_right,Nat.cast_add,Nat.cast_one]
      ring

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
