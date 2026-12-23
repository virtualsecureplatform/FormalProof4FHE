module
public import FormalProof4FHE.TFHE.PBSVisitsBounds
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

def excess := Occupancy.discrepancy A B 1 bad
def allExcess := Occupancy.discrepancy A B 1 (fun _ => True)
def score := Occupancy.collisions A B

theorem nonnegative : 0 ≤ excess t d bits rows g bad os p q r tail :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) (flag_nonneg _)

theorem difference : paid t d bits rows g bad os tail - priced t d bits rows g bad os p q r tail ≤
    excess t d bits rows g bad os p q r tail := by
  have hh := Occupancy.variational A B 1 bad bad (fun _ h => h)
  rw [Occupancy.split_value,one_mul] at hh
  exact hh

theorem submass : excess t d bits rows g bad os p q r tail ≤ paid t d bits rows g bad os tail := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (max_le ?_
    (actual_pos _ _ _ _ _ _ _ _)) (flag_nonneg _)
  rw [one_mul]
  exact sub_le_self _ (reference_pos _ _ _ _ _ _ _ _ _ _ _)

theorem discard : excess t d bits rows g bad os p q r tail ≤
    allExcess t d bits rows g os p q r tail :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (monoFlag fun _ => trivial) (le_max_right _ _)

theorem quadratic (hd : 42 ≤ d) : allExcess t d bits rows g os p q r tail ≤
    score t d bits rows g os p q r tail / 4 := by
  simpa only [mul_one,allExcess,score] using Occupancy.quadratic A B 1 (fun _ => True)
    (reference_pos _ _ _ _ _ _ _ _ _ _) (support _ _ _ _ _ _ _ _ _ _ hd) zero_lt_one

/-- The interval applies to a suffix after any fixed initial schedule,
including when both parts share the same masks and errors. -/
theorem interval (H : Hybrid.Budget d p q) (hr : r ≤ p) (hg : accurate t d bits g bad) :
    (F) os + excess t d bits rows g bad os p q r tail ≤ (F) N ∧
    (F) N ≤ (F) os + excess t d bits rows g bad os p q r tail + tail.length * (1/2^r) := by
  exact ⟨(add_le_add le_rfl (submass _ _ _ _ _ _ _ _ _ _ _)).trans
    (bounds t d bits rows g bad os tail H.low hg).1,
    (exact_interval t d bits rows g bad os p q r tail H hr hg).2.trans
      (add_le_add (add_le_add le_rfl (difference _ _ _ _ _ _ _ _ _ _ _)) le_rfl)⟩
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
