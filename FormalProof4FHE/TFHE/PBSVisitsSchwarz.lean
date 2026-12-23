module
public import FormalProof4FHE.TFHE.PBSVisitsLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Visits
open Double Triple.Dormant Hybrid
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

local notation "Y" => paid t d bits rows g bad os tail
local notation "Z" => priced t d bits rows g bad os p q r tail
local notation "L" => (tail.length : ℝ)
local notation "V" => score t d bits rows g os p q r tail

theorem score_nonneg : 0 ≤ V := Finset.sum_nonneg (fun _ _ =>
  div_nonneg (sq_nonneg _) (reference_pos _ _ _ _ _ _ _ _ _ _ _))

theorem schwarz (hd : 42 ≤ d) : Y ^ 2 ≤ V * Z := by
  unfold paid priced subtotal score Occupancy.collisions
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => div_nonneg (sq_nonneg _) (reference_pos _ _ _ _ _ _ _ _ _ _ _))
    (fun i _ => mul_nonneg (reference_pos _ _ _ _ _ _ _ _ _ _ _) (flag_nonneg _)) ?_
  intro i _
  by_cases h : bad i
  · rw [flag_true h,mul_one,mul_one]
    by_cases hb : B i = 0
    · rw [support _ _ _ _ _ _ _ _ _ _ hd i hb,hb]
      simp
    rw [div_mul_cancel₀ _ hb]
  rw [flag_false h,mul_zero,mul_zero,mul_zero]
  norm_num

/-- Apply Cauchy to the actual and reference counts only after
pooling times, and use the spare budget from the earlier gates. -/
theorem optimized (H : Hybrid.Budget d p q) (hr : r ≤ p) (hg : accurate t d bits g bad)
    {a : ℝ} (ha : 0 ≤ a) (hc : V * (L * (1/2^r) - L * Hybrid.initial) ≤ a^2) :
    (F) N ≤ (F) os + a + L * Hybrid.initial := by
  have h : Z ≤ L * (1/2^r) - L * Hybrid.initial :=
    le_sub_iff_add_le.mpr (prices t d bits rows g bad os p q r tail H hr hg)
  have he := le_of_sq_le_sq ((schwarz t d bits rows g bad os p q r tail H.low).trans
    ((mul_le_mul_of_nonneg_left h (score_nonneg _ _ _ _ _ _ _ _ _ _)).trans hc)) ha
  exact (bounds t d bits rows g bad os tail H.low hg).2.trans
    (add_le_add (add_le_add le_rfl he) le_rfl)
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
