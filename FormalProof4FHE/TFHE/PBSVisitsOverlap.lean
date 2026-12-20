module
public import FormalProof4FHE.TFHE.PBSVisitsSlack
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

/-- The two indices are for evaluating a finite sum. Each run uses
just one shared key, including the initial part of the program. -/
def average (f : Hybrid.Base n → SwitchMasks → ℝ) :=
  Hybrid.mean rows fun y => 𝔼 U, f y U

theorem avg_sum (f : D → Hybrid.Base n → SwitchMasks → ℝ) :
    (∑ i, average rows (f i)) = average rows (fun y U => ∑ i, f i y U) := by
  unfold average Hybrid.mean
  simp only [Finset.expect_sum_comm,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_mul (v : ℝ) (f : Hybrid.Base n → SwitchMasks → ℝ) :
    average rows f * v = average rows (fun y U => f y U * v) := by
  simp only [average,Hybrid.mean,Finset.sum_mul,mul_assoc,Finset.expect_mul]

theorem avg_div (v : ℝ) (f : Hybrid.Base n → SwitchMasks → ℝ) :
    average rows f / v = average rows (fun y U => f y U / v) := by
  simp only [div_eq_mul_inv,avg_mul]

def overlap (y : Hybrid.Base n) (U : SwitchMasks) :=
  ∑ i, flag (hit t d bits g os x W i tail) *
    flag (hit t d bits g os y U i tail) / B i

theorem coincidence : score t d bits rows g os p q r tail =
    average rows fun y U => average rows (overlap t d bits rows g os y U p q r tail) := by
  let f := fun i y U => flag (hit t d bits g os y U i tail)
  have h (i : D) : A i = average rows (f i) := rfl
  have ht (i : D) : A i ^ 2 / B i =
      average rows (fun y U => average rows (fun z V => f i y U * f i z V / B i)) := by
    rw [h,sq,avg_mul,avg_div]
    refine congrArg (average rows) (funext fun y => funext fun U => ?_)
    rw [mul_comm,avg_mul,avg_div]
    exact congrArg (average rows) (funext fun z => funext fun V =>
      congrArg (fun a => a / B i) (mul_comm _ _))
  unfold score Occupancy.collisions
  simp only [ht,avg_sum]
  rfl
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
