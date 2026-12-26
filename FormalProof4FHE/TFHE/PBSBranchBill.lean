module
public import FormalProof4FHE.TFHE.PBSBranchRepeat
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Circuit.Radius (missed base outputFailure)
variable (f : Route.Score)

def charge (os : List Op) (o : Op) := if f os o < 4096 then f os o else 113

def total : List Op → ℕ
  | [] => 0
  | o::os => total os + charge f os o

def paid (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬exceptional v.1 ∧ FourStep.miss 55 bits t os o v ∧
    (f os o < 4096 ∨ atGate bits t 55 measured os o v)

def somePaid (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => somePaid v os ∨ paid bits t f os o v

theorem covered_bound (hf : priced n 55 f) (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (paid bits t f os o)) ≤ (charge f os o:ℝ)/2^50 := by
  rw [charge]
  split
  next h =>
    refine (measureReal_mono ?_).trans (hf bits rows t os o h)
    exact fun _ hv => ⟨hv.1,hv.2.1⟩
  next h =>
    refine (measureReal_mono ?_).trans
      (risk_bound bits rows t 55 113 _ _ Coupled.valid55 (by simpa using FourStep.amount55) os o)
    exact fun _ hv => ⟨hv.1,hv.2.2.resolve_left h⟩

theorem bill (hf : priced n 55 f) (os : List Op) :
    (stockLaw rows (n+1)).real {v | somePaid bits t f v os} ≤ (total f os:ℝ)/2^50 := by
  induction os with
  | nil => simp [somePaid,total]
  | cons o os ih =>
    rw [total,Nat.cast_add,add_div]
    exact (measureReal_union_le _ _).trans (add_le_add ih (covered_bound bits rows t f hf os o))

theorem sum_eq (os : List Op) (ha : Route.accepts f 4095 os) :
    total f os = Route.total f os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have hh : f os o < 4096 := Nat.lt_succ_of_le ha.2
    rw [total,Route.total,ih ha.1,charge,Route.charge,ite_eq_left hh,ite_eq_left hh]

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
