import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothFamily

/-! # Explicit loss for radii chosen separately at each parameter -/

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

noncomputable def rowCharge (P : Polynomial ℕ) :=
  P * (rowPolynomial * ((Polynomial.X+1)^4 + 3))

theorem charge_eval (P : Polynomial ℕ) :
    (rowCharge P).eval k = P.eval k * (M₀ * (scale k ^ 4 + 3)) := by
  simp only [rowCharge,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval]
  rfl

theorem tolerance_tax (Q : Polynomial ℕ) :
    tax k (tolerance Q k) ≤ ((Q.eval k + 1 : ℕ) : ℝ) * overhead M₀ k := by
  unfold tax tolerance overhead Reduction.loss
  rw [mul_left_comm (↑(Q.eval k + 1 : ℕ) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  conv_rhs => rw [mul_add, ← mul_div_assoc]
  apply add_le_add
  · rw [Nat.cast_mul]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.le_add_left 1 (Q.eval k))

theorem tax_covered (P Q : Polynomial ℕ)
    (h : (rowCharge P).eval k * (Q.eval k + 1) ≤ 2^k) :
    ((P.eval k : ℕ):ℝ) * tax k (tolerance Q k) ≤ 1 := by
  rw [charge_eval] at h
  refine le_trans (mul_le_mul_of_nonneg_left ((tolerance_tax k Q).trans
    (mul_le_mul_of_nonneg_left (overhead_le M₀ k) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) ?_
  rw [div_pow,one_pow,mul_one_div,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),
    one_mul,← Nat.cast_mul,← Nat.cast_mul]
  rw [mul_comm (Q.eval k+1),← mul_assoc]
  exact_mod_cast h

noncomputable def equationCharge (P : Polynomial ℕ) :=
  (rowCharge P + 1) * ((samplesPoly+1) * (size+1+size+1) + 1)

noncomputable def nativeRequest (b : ℕ) : Polynomial ℕ :=
  Polynomial.C b + size + 1 + size

theorem request_le (b : ℕ) :
    (slack (nativeRequest b)).eval k + 1 ≤
      (((samplesPoly+1) * (size+1+size+1) + 1).eval k) * (b+1) := by
  simp only [slack,nativeRequest,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_C]
  rw [add_mul _ 1 (b+1),one_mul,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith)) (by omega)

theorem request_covered (P : Polynomial ℕ) (b : ℕ)
    (h : (equationCharge P).eval k * (b+1) ≤ 2^k) :
    ((P.eval k : ℕ):ℝ) * tax k (tolerance (slack (nativeRequest b)) k) ≤ 1 ∧
    publicSamples k * allowance (nativeRequest b) k ≤ wideRadius k := by
  rw [equationCharge,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,mul_assoc] at h
  have hh := (Nat.mul_le_mul_left ((rowCharge P).eval k + 1) (request_le k b)).trans h
  refine ⟨tax_covered k P _ ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hh),?_⟩
  have ht := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hh
  rw [slack,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,samples_eval,
    Polynomial.eval_add,Polynomial.eval_one] at ht
  rw [allowance,← mul_assoc,mul_comm _ (GSWOneCircular.weight k),wideRadius]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
    ((Nat.le_succ _).trans (ht.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
