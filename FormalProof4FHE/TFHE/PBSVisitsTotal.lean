module
public import FormalProof4FHE.TFHE.PBSVisitsReference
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

def subtotal (a : D → ℝ) (f : D → Prop) := ∑ i, a i * flag (f i)
def paid := subtotal A bad
def priced := subtotal B bad

theorem paid_zero : paid t d bits rows g bad os [] = 0 := by simp [paid,subtotal,actual_nil]

theorem priced_zero : priced t d bits rows g bad os p q r [] = 0 := by
  simp [priced,subtotal,reference]

theorem amount (hd : 42 ≤ d) (hg : accurate t d bits g bad) :
    subtotal (added t d bits rows g os o) bad = Occupancy.target t d bits rows os o := by
  unfold subtotal added Occupancy.target
  rw [Occupancy.probabilities]
  refine congrArg (Hybrid.mean rows) (funext fun x => ?_)
  refine Finset.expect_congr rfl fun W _ => ?_
  exact congrArg flag (propext (retained t d bits g bad os o x W hd hg))

theorem priced_amount (hg : accurate t d bits g bad) :
    subtotal (credit t d bits rows g os o p q r) bad =
      c * Occupancy.benchmark t d bits rows os o := by
  have he (x) : bad ∘ g os o x = Occupancy.miss t d bits os o x :=
    funext fun a => propext (hg os o x a)
  unfold subtotal credit Occupancy.refMass Occupancy.benchmark
  simp only [mul_assoc,← Finset.mul_sum]
  rw [Occupancy.probabilities]
  simp only [he]

theorem paid_step (hd : 42 ≤ d) (hg : accurate t d bits g bad) :
    paid t d bits rows g bad os (o::tail) = paid t d bits rows g bad os tail +
      Occupancy.target t d bits rows N o := by
  rw [←amount t d bits rows g bad N o hd hg]
  simp only [paid,subtotal,actual_step,add_mul,Finset.sum_add_distrib]

theorem priced_step (hg : accurate t d bits g bad) :
    priced t d bits rows g bad os p q r (o::tail) = priced t d bits rows g bad os p q r tail +
      Occupancy.scale N o p q r * Occupancy.benchmark t d bits rows N o := by
  rw [←priced_amount t d bits rows g bad N o p q r hg]
  simp only [priced,subtotal,reference,add_mul,Finset.sum_add_distrib]
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
