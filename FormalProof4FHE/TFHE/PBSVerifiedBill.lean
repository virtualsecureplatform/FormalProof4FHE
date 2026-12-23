module
public import FormalProof4FHE.TFHE.PBSPivotPaths
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verified
open Double Triple.Dormant Fiber Slide

open Circuit.Radius (missed base)
open Branch (atGate measured gap novel split_gate priced)
set_option exponentiation.threshold 8192
variable {n d k c a : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
variable (f : Route.Score)

def charge (c : ℕ) (os : List Op) (o : Op) := if f os o < 4096 then f os o else c

def total (c : ℕ) : List Op → ℕ
  | [] => 0
  | o::os => total c os + charge f c os o

def paid (d : ℕ) (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬exceptional v.1 ∧ FourStep.miss d bits t os o v ∧
    (f os o < 4096 ∨ atGate bits t d measured os o v)

def somePaid (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => somePaid d v os ∨ paid bits t f d os o v

theorem covered_bound (hc : Tilt.check d k c a) (hf : priced n d f) (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (paid bits t f d os o)) ≤ (charge f c os o:ℝ)/2^50 := by
  rw [charge]
  split
  next h =>
    refine (measureReal_mono ?_).trans (hf bits rows t os o h)
    exact fun _ hv => ⟨hv.1,hv.2.1⟩
  next h =>
    refine (measureReal_mono ?_).trans
      ((Tilt.risk bits rows t d os o).trans (Tilt.valid hc).1)
    exact fun _ hv => ⟨hv.1,hv.2.2.resolve_left h⟩

theorem bill (hc : Tilt.check d k c a) (hf : priced n d f) (os : List Op) :
    (stockLaw rows (n+1)).real {v | somePaid bits t f d v os} ≤ (total f c os:ℝ)/2^50 := by
  induction os with
  | nil => simp [somePaid,total]
  | cons o os ih =>
    rw [total,Nat.cast_add,add_div]
    exact (measureReal_union_le _ _).trans (add_le_add ih (covered_bound bits rows t f hc hf os o))

theorem sum_eq (c limit : ℕ) (hl : limit < 4096) (os : List Op) (ha : Route.accepts f limit os) :
    total f c os = Route.total f os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have hh : f os o < 4096 := ha.2.trans_lt hl
    rw [total,Route.total,ih ha.1,charge,Route.charge,ite_eq_left hh,ite_eq_left hh]

end Circuit.Verified
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
