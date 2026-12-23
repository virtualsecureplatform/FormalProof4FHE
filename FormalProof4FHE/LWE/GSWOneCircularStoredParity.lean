import FormalProof4FHE.LWE.GSWOneCircularOverlapSearch

/-! # Parity queries on arbitrary binary LWE masks with a fixed signal -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling
open Overlap (count parity count_label choose choice_bind agree agreement wrong)

variable {q n m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Tape" => Fin m → ZMod q
local notation "Masks" => Matrix (Fin n) (Fin m) (ZMod q)
variable (K : BatchTranscript (ZMod q) n m → ProbComp Bool)


def rankOne (u : Bits n) (R : Tape) : Masks := fun i j ↦ R j * binaryEmbed u i

omit [NeZero q] in
theorem phase (s u : Bits n) (R : Tape) :
    vecMul (binaryEmbed s) (rankOne u R) = ((count s u).val : ZMod q) • R := by
  funext i
  change dotProduct (binaryEmbed s) (R i • binaryEmbed u) = _ * R i
  rw [dotProduct_smul, Query.inner, smul_eq_mul, mul_comm]
  rfl

def probe (u : Bits n) (j : Fin (n+1)) (X : Raw) : ProbComp Bool := do
  let R ← $ᵗ (Tape)
  K (X.1 - rankOne u R, X.2 - (j.val : ZMod q) • R)

def smear (c : ZMod q) (X : Raw) : ProbComp Bool := do
  let R ← $ᵗ (Tape)
  K (X.1, X.2 + c • R)

def high := smear K ((2 : ZMod q)^a)

variable (s u : Bits n) (f : Fin m → ZMod q)

def draw : ProbComp Raw := do
  let A ← $ᵗ Masks
  let e ← ProbComp.sampleIID m χ
  return (A, vecMul (binaryEmbed s) A + f + e)

theorem law (j : Fin (n+1)) :
    evalDist (draw χ s f >>= probe K u j) =
      evalDist (draw χ s f >>= smear K ((count s u).val - (j.val : ZMod q))) := by
  simp only [draw, probe, smear, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap, evalDist_bind_bind_swap ($ᵗ Masks)]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [evalDist_bind_bind_swap, evalDist_bind_bind_swap ($ᵗ Masks)]
  refine evalDist_bind_congr' _ fun R ↦ ?_
  let E := Equiv.addRight (rankOne u R)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simp only [E, Equiv.coe_addRight, add_sub_cancel_right, vecMul_add, phase, sub_smul]
  congr 2
  abel

theorem correct :
    evalDist (draw χ s f >>= probe K u (count s u)) = evalDist (draw χ s f >>= K) := by
  rw [law, sub_self]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  simp only [smear, zero_smul, add_zero, Prod.mk.eta]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem absorb (c : ZMod q) (hc : c ∣ (2 : ZMod q)^a) (X : Raw) :
    evalDist (smear (high a K) c X) = evalDist (smear K c X) := by
  obtain ⟨w,hw⟩ := hc
  unfold high smear
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Tape)) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let E := Equiv.addRight (w • z)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun R ↦ ?_
  simp only [E, Equiv.coe_addRight, smul_add, smul_smul, hw, add_assoc]

theorem cancel {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) (j : Fin (n+1)) (hj : count s u ≠ j) :
    evalDist (draw χ s f >>= probe (high a K) u j) =
      evalDist (draw χ s f >>= probe K u j) := by
  rw [law, law]
  exact evalDist_bind_congr' _ (absorb a K _ (wrong a hq hd _ _ hj))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
