module
public import FormalProof4FHE.TFHE.PBSCellShiftOutput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Smooth

set_option exponentiation.threshold 20000
/-- Smoothing after applying the multiplicity of an operand. For a
doubled word use the two inverse intervals of half the width. -/
def region (reuse : Bool) (z : Suffix → ℤ) (v : Poly) :=
  ∀ i, band 22136 (factor reuse * v (ix i) + z i)

open Folded (liftHalf)

theorem halves (x z : ℤ) (h : band 22136 (2*x+z)) :
    ∃ a : Fin 2, band 11068 (x + liftHalf z a) := by
  obtain ⟨e,hl,hh,he⟩ := h
  rcases lt_or_ge ((x+z/2)%4294967296) 2147483648 with ha|ha
  · refine ⟨0,e/2,?_,?_,?_⟩ <;> norm_num [liftHalf,Int.ModEq] at he ⊢ <;> omega
  refine ⟨1,e/2,?_,?_,?_⟩ <;> norm_num [liftHalf,Int.ModEq] at he ⊢ <;> omega

def gridCost : ℝ := (174/33554432)^394

theorem box {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f)
    (reuse : Bool) (z : Suffix → ℤ) :
    (𝔼 a, flag (region reuse z (f a))) ≤ gridCost := by
  have he : Function.Injective ix := by
    intro i j hij
    have hu := congrArg Fin.val hij
    simp only [ix] at hu
    exact Fin.ext (Nat.succ.inj hu)
  cases reuse
  · simp only [region,factor,Bool.false_eq_true,ite_false,one_mul]
    simpa only [gridCost,Fintype.card_fin,show switched stock = 394 by rfl,Nat.cast_ofNat]
      using Smooth.grid_bound h ix he z 22136 174 (by decide)
  let P := fun (w : Suffix → Fin 2) a =>
    ∀ i, band 11068 (f a (ix i) + liftHalf (z i) (w i))
  have hw (w : Suffix → Fin 2) : (𝔼 a, flag (P w a)) ≤ (87/33554432)^394 := by
    simpa only [P,Fintype.card_fin,show switched stock = 394 by rfl,Nat.cast_ofNat]
      using Smooth.grid_bound h ix he (fun i => liftHalf (z i) (w i)) 11068 87 (by decide)
  refine le_trans ?_ ((Four.sum_bound P hw).trans ?_)
  · refine Finset.expect_le_expect fun a _ => monoFlag fun ha => ?_
    choose w hw using (fun i => halves _ _ (ha i))
    exact ⟨w,hw⟩
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num [gridCost]

theorem test (b : Bool) (z : Suffix → ℤ) :
    AngleCount.Test (region b z) gridCost where
  respects _ _ he h a := (h a).congr (((he _).symm.mul_left _).add_right _)
  spread _ h := box h b z
  nonneg := by unfold gridCost;positivity
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
