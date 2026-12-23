import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityList
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Compiling each parity list candidate to a ternary SIS circuit -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open IntervalCover.Circuit.Gates.Elimination
abbrev Predictor := Matrix (Fin (scale k)) (Fin (dimension k)) (ZMod (modulus k)) →
    Secret k → Bool

def small (g : Predictor k) (b : ℕ) :=
  ∀ x, Builds (matrixSignals k) {fun A ↦ g A x} b

noncomputable def candidate (p : ℕ) (g : Predictor k) (s : U) (a : Tape N (Query.depth p k))
    (l : Tape 1 (Query.depth p k)) : KernelSolver k :=
  fun A ↦ binaryEmbed (decode (g A) a l) - binaryEmbed s

theorem candidate_fits (p : ℕ) (g : Predictor k) (s : U) (a : Tape N (Query.depth p k))
    (l : Tape 1 (Query.depth p k)) (B : Polynomial ℕ) (hg : small k g (B.eval k)) :
    kernelFits k (candidate k p g s a l)
      ((Disclosure.Selective.extractPoly (votePoly p B)).eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  intro i
  have ha : Builds (matrixSignals k) {fun A ↦ decode (g A) a l i}
      ((votePoly p B).eval k) := by
    apply Builds.budget _ (vote_bound p k B)
    exact vote_size false (fun A j ↦ xor (points l j 0)
      (g A (Parity.combine (axis i) (points a j))))
      (fun j ↦ combine (hg (Parity.combine (axis i) (points a j)))
        (.constant _ (points l j 0)) (fun z b ↦ xor b z))
  have hb := IntervalCover.Circuit.Gates.Validation.select (w := W) ha (constant (1:R))
  have hs := plus hq hb (constant (-(binaryEmbed s i : R)))
  simp only [candidate,Pi.sub_apply,sub_eq_add_neg]
  apply hs.budget
  simp only [Disclosure.Selective.extractPoly,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
  unfold adder width scale
  omega

theorem grid_size (p : ℕ) (hk : 1 ≤ k) :
    2 * (N:ℝ) * ((k:ℝ)^p)^2 ≤ (2:ℝ)^Query.depth p k := by
  rw [← pow_mul,Nat.mul_comm p 2]
  have he : 2 * N * k^(2*p) ≤ Query.budget p k := by
    unfold Query.budget
    rw [mul_assoc,mul_comm 2]
    gcongr <;> omega
  exact_mod_cast he.trans ((Nat.le_succ _).trans (Query.depth_lower p k).le)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
