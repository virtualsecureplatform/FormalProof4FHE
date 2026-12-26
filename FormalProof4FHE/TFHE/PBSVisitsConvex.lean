module
public import FormalProof4FHE.TFHE.PBSVisitsSchwarz
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Visits
open Double Triple.Dormant Hybrid

theorem combine_cost {a b x y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hf : b = 0 → a = 0) (hg : y = 0 → x = 0) :
    (a+x)^2/(b+y) ≤ a^2/b + x^2/y := by
  rcases hb.eq_or_lt with h|h
  · rw [hf h.symm,←h]
    simp
  rcases hy.eq_or_lt with r|r
  · rw [hg r.symm,←r]
    simp
  field_simp
  nlinarith only [sq_nonneg (a*y-x*b)]

open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)

local notation "R" => Occupancy.realMass t d bits rows os o (g os o)
local notation "S" => Occupancy.refMass t d bits rows os o (g os o)
local notation "c" => Occupancy.scale os o p q r
local notation "A" => actual t d bits rows g os tail
local notation "B" => reference t d bits rows g os p q r tail
variable [Fintype D]

omit [Fintype D] in
theorem point (hd : 42 ≤ d) (i : D) :
    actual t d bits rows g os (o::tail) i ^ 2 /
      reference t d bits rows g os p q r (o::tail) i ≤
      A i ^ 2 / B i + Occupancy.realMass t d bits rows N o (g N o) i ^ 2 /
      Occupancy.refMass t d bits rows N o (g N o) i / Occupancy.scale N o p q r := by
  rw [actual_step,reference]
  refine (combine_cost (reference_pos _ _ _ _ _ _ _ _ _ _ _)
    (credit_pos _ _ _ _ _ _ _ _ _ _ _) (support _ _ _ _ _ _ _ _ _ _ hd i)
    (free _ _ _ _ _ _ _ _ _ _ hd i)).trans (add_le_add le_rfl ?_)
  rw [credit,mul_comm (Occupancy.scale _ _ _ _ _),←div_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (added_pos _ _ _ _ _ _ _ _) (discount _ _ _ _ _ _ _ _) 2)
    (Occupancy.prob_nonneg _ _ _ _ _)) (Occupancy.scale_nonneg _ _ _ _ _)

theorem subsum (hd : 42 ≤ d) :
    score t d bits rows g os p q r (o::tail) ≤ score t d bits rows g os p q r tail +
      Occupancy.score t d bits rows N o (g N o) / Occupancy.scale N o p q r := by
  unfold score Occupancy.score Occupancy.collisions
  rw [Finset.sum_div,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => point t d bits rows g os o p q r tail hd i
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
