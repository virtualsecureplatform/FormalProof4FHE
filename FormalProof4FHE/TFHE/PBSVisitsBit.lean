module
public import FormalProof4FHE.TFHE.PBSVisitsConvex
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

theorem tag_mass {I : Type} [Fintype I] [Nonempty I] (s : Hybrid.Base n → I → Prop)
    (f : Hybrid.Base n → I → Frame) (b y : Bool) (i : D) :
    Occupancy.prob rows (fun z w => (b,g os o z w)) s f (y,i) =
      if b = y then Occupancy.prob rows (g os o) s f i else 0 := by
  unfold Occupancy.prob Occupancy.mass
  by_cases hb : b = y
  · simp only [hb,ite_true,Function.comp_apply,Prod.mk.injEq,true_and]
  simp only [Function.comp_apply,Prod.mk.injEq,hb,ite_false,false_and,and_false,
    flag_false (fun h : False => h),Fintype.expect_const]
  exact Occupancy.mean_zero _ _

theorem tag_score [Fintype D] (b : Bool) :
    Occupancy.score t d bits rows os o (fun z w => (b,g os o z w)) =
      Occupancy.score t d bits rows os o (g os o) := by
  unfold Occupancy.score Occupancy.collisions Occupancy.realMass Occupancy.refMass
  rw [Fintype.sum_prod_type]
  simp only [tag_mass]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true]
  · intro y _ hy
    simp [Ne.symm hy]
  simp

theorem rotation_score :
    Occupancy.score t d bits rows os o (rotation bits os o) =
      Occupancy.score t d bits rows os o Occupancy.rotation :=
  tag_score t d bits rows (fun _ _ => Occupancy.rotation) os o (intended bits os o)
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
