import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixProposalTest

/-! # Checking the original public prefix with a polynomial alphabet -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

def alphabet (j : ℕ) := 32 * depth j * (4 * (dimension j + 1))
def unitError (j : ℕ) := modulus j / alphabet j
def digit (x : R) := x.val / (unitError k + 1)
def snap (x : R) : R := ↑(digit k x * (unitError k + 1))

theorem digit_bound (x : R) : digit k x < alphabet k := by
  have h : 0 < alphabet k := by unfold alphabet depth scale; positivity
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  rw [Nat.mul_comm]
  exact x.val_lt.trans ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _))

theorem snap_error (x : R) : Dual.mag (x - snap k x) ≤ unitError k := by
  have he : x - snap k x = (↑(x.val % (unitError k + 1)) : R) := by
    rw [sub_eq_iff_eq_add,snap,digit,← Nat.cast_add,mul_comm,Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  rw [he]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

def checkRadius (j : ℕ) := wideRadius j + (dimension j + 1) * unitError j

theorem public_margin : ∀ᶠ j in Filter.atTop, 2 * checkRadius j ≤ Approx.tolerance j := by
  filter_upwards [eventually_polynomial_lt (64 * (Polynomial.X+1)^2),
    Filter.eventually_ge_atTop 1] with j hj hj'
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] at hj
  have hh : 2 * wideRadius j ≤ Approx.slack j := by
    apply (Nat.le_div_iff_mul_le (by unfold depth scale; positivity : 0 < 32 * depth j)).mpr
    rw [← radius_eq j hj']
    have hs : 64 * depth j ≤ 2 ^ scale j :=
      (show 64 * depth j ≤ 2^j from hj.le).trans (Nat.pow_le_pow_right (by decide) (by unfold scale; omega))
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (wideRadius j) hs)
  have hu : 4 * ((dimension j + 1) * unitError j) ≤ Approx.slack j := by
    rw [← Nat.mul_assoc,unitError,alphabet,← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  unfold checkRadius Approx.tolerance
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
