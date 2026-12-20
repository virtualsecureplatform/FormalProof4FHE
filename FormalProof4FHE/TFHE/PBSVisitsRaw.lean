module
public import FormalProof4FHE.TFHE.PBSVisitsExamples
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

/-- Labels first seen in the continuation, without checking a single
output or stopping at any failure in the sampled program. -/
def reaches (i : D) :=
  seen t bits g x W i N ∧ ¬seen t bits g x W i os

omit [Fintype D] in
theorem grows (i : D) (h : seen t bits g x W i os) : seen t bits g x W i N := by
  induction tail with
  | nil => exact h
  | cons a l ih => exact Or.inl ih

omit [Fintype D] in
theorem first_time (i : D) (hh : hit t d bits g os x W i tail) :
    reaches t bits g os x W tail i := by
  refine ⟨occurred _ _ _ _ _ _ _ _ _ hh,?_⟩
  induction tail with
  | nil => exact False.elim hh
  | cons a l ih =>
    rcases hh with h|h
    · exact ih h
    intro hs
    exact h.1.2 (h.2.symm ▸ grows t bits g os x W l i hs)

def raw (i : D) := average rows fun y U => flag (reaches t bits g os y U tail i)
def rawScore := Occupancy.collisions (raw t bits rows g os tail) B

omit [Fintype D] in
theorem raw_dominates (i : D) : A i ≤ raw t bits rows g os tail i := by
  unfold actual raw average
  exact Hybrid.mean_le rows fun _ => Finset.expect_le_expect fun _ _ =>
    monoFlag (first_time _ _ _ _ _ _ _ _ _)

/-- A zero reference mass contributes zero on both sides. The
support proof applies to actual first visits on admitted paths. -/
theorem raw_upper : score t d bits rows g os p q r tail ≤
    rawScore t d bits rows g os p q r tail :=
  Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (actual_pos _ _ _ _ _ _ _ _) (raw_dominates _ _ _ _ _ _ _ _) 2)
    (reference_pos _ _ _ _ _ _ _ _ _ _ _)
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
