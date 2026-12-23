import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleGates

/-! # A fixed smaller coefficient and superpolynomial error radius -/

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

def rootRadius (i : ℕ) := 2^(Nat.sqrt i)
def rootFactor (i : ℕ) := 2^(i-2*Nat.sqrt i)
def rootCoefficient (i : ℕ) := 2^(i+2+2*Nat.sqrt i)

theorem root_dominates (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, P.eval i ≤ rootRadius i := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (eventually_polynomial_lt
    (P.comp ((Polynomial.X+1)^2)))
  filter_upwards [eventually_ge_atTop (a^2)] with i hi'
  have h : a ≤ Nat.sqrt i := by
    by_contra! hn
    exact (Nat.lt_succ_sqrt' i).not_ge
      ((Nat.pow_le_pow_left (show Nat.sqrt i + 1 ≤ a by omega) 2).trans hi')
  have hb := ha _ h
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one] at hb
  refine le_trans ?_ hb.le
  simp_rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ ↦ Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' i).le _))

theorem root_room (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, rootFactor i * (rootRadius i + dimension i) ≤ exponentialRadius P i := by
  filter_upwards [root_dominates (2*(P+1)),root_dominates size,eventually_ge_atTop 4]
    with i hp hn hi'
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_one] at hp
  rw [size_eq] at hn
  have hh : 2*Nat.sqrt i ≤ i := by nlinarith [Nat.sqrt_le' i]
  rw [exponentialRadius,Nat.le_div_iff_mul_le (Nat.succ_pos _),mul_assoc]
  calc
    _ ≤ rootFactor i * ((rootRadius i + rootRadius i) * (P.eval i+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hn _))
    _ ≤ rootFactor i * (rootRadius i * rootRadius i) := by
      rw [← two_mul,mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = 2^i := by
      unfold rootRadius rootFactor
      rw [← pow_add,← pow_add,show i-2*Nat.sqrt i+(Nat.sqrt i+Nat.sqrt i) = i by omega]

theorem root_product (hk : 4 ≤ k) : rootFactor k * rootCoefficient k = D := by
  have hh : 2*Nat.sqrt k ≤ k := by nlinarith [Nat.sqrt_le' k]
  rw [Disclosure.Selective.Counts.radix_size k (by omega),rootFactor,rootCoefficient,← pow_add]
  unfold scale
  congr 1
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
