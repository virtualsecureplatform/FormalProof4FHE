import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixListChoice

/-! # Hamming balls for recovery after quadratic corrections -/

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
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

def ballTest (y : Secret k) :=
  decide ((LatticeCrypto.centeredRepr (distance k y s : R)).natAbs ≤ d)

def ballAnswer : Guess k := fun v i ↦ if ballTest k s d (f v) then s i else !(s i)

theorem ball_answer (v : View k) :
    ballAnswer k f s d v = s ↔ ballTest k s d (f v) = true := by
  constructor
  · intro h
    have h₀ := congrFun h (0 : Fin N)
    by_contra hn
    cases hs : s 0 <;> simp [ballAnswer,hn,hs] at h₀
  intro h
  funext i
  simp [ballAnswer,h]

theorem distance_word (y : Secret k) : (distance k y s : R) =
    ∑ i, if decide (y i ≠ s i) then (1:R) else 0 := by
  simp only [distance,decide_eq_true_eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

noncomputable def ballPoly (B : Polynomial ℕ) :=
  let a := (Polynomial.X+1)^2
  let h := Tangent.Clique.Direct.Flip.Original.size * (a*((B+0+1)+0+1) + a*(4*a+2))
  (h+a+(h+a)+1) + 0 + 1

set_option maxHeartbeats 600000 in
theorem ball_gates (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    Fits k (ballAnswer k f s d) ((ballPoly B).eval k) := by
  have hq : modulus k = 2^w := by unfold modulus; rfl
  have h (i : Fin N) := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
    (hf i) (Builds.constant (StoredParity.Circuit.wires k) (s i))
    (fun a b ↦ decide (a ≠ b))
  have hv := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ IntervalCover.Circuit.Gates.Validation.select (h i) (constant (1:R))) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hv
  have ht := interval hq hv d
  intro i
  simp only [ballPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq]
  simp only [ballAnswer,ballTest,distance_word]
  exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine ht
    (Builds.constant _ (s i)) (fun a b ↦ if a then b else !b)

theorem distance_room : ∀ᶠ j in Filter.atTop, 2 * dimension j < modulus j := by
  filter_upwards [eventually_polynomial_lt (2 * Tangent.Clique.Direct.Flip.Original.size)] with j hj
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Tangent.Clique.Direct.Flip.Original.size_eq] at hj
  apply lt_of_lt_of_le hj
  unfold modulus
  apply Nat.pow_le_pow_right (by decide)
  unfold scale
  nlinarith

theorem ball_exact (hk : 2 * N < modulus k) (y : Secret k) :
    ballTest k s d y = true ↔ distance k y s ≤ d := by
  have hh : distance k y s ≤ N := (Finset.card_le_univ _).trans (by simp)
  have he : (distance k y s : R).val = distance k y s := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  unfold ballTest
  rw [decide_eq_true_eq,LatticeCrypto.centeredRepr_of_le (by rw [he]; omega),he,Int.natAbs_natCast]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
