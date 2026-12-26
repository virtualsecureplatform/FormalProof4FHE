module
public import FormalProof4FHE.TFHE.PBSLevelSixDrop
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)

open MixedCount (large)
def outside (b : Rotor.C) : ℕ := if 3 ≤ b.val ∧ b.val ≤ 29 then 1 else 0

def base (b : C) : ℕ :=
  if b = 3 ∨ b = 61 then 44 else if b = 21 ∨ b = 43 then 16 else 2

theorem cases_of_cost (b : C) (h : outside (lower b) ≠ 0) :
    (b = 3 ∨ b = 61) ∨ (b = 21 ∨ b = 43) ∨ MixedCount.large b := by
  revert h
  exact (by unfold MixedCount.large;decide +kernel : ∀ b : C, outside (lower b) ≠ 0 →
    (b = 3 ∨ b = 61) ∨ (b = 21 ∨ b = 43) ∨ MixedCount.large b) b

theorem room (b : C) (ha : odd a) (hc : 45 ≤ (places q (point a)).card)
    (hn : ¬ useful q) (ho : outside (lower b) ≠ 0) :
    count q a b ≤ base b + 2 * MixedCount.copies q a b := by
  rcases cases_of_cost b ho with h|h|h
  · rw [base,ite_eq_left h]
    have hh : ¬ 45 ≤ count q a b := fun hx => hn ⟨a,ha,hc,.inr (.inl ⟨b,h,hx⟩)⟩
    omega
  · have hh : ¬ 17 ≤ count q a b := fun hx => hn ⟨a,ha,hc,.inr (.inr ⟨b,h,hx⟩)⟩
    unfold base
    split_ifs <;> omega
  rw [MixedCount.copies,ite_eq_left h,base]
  split_ifs <;> omega

theorem first_table : ∑ b, base b * outside (lower b) = 220 := by decide +kernel
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
