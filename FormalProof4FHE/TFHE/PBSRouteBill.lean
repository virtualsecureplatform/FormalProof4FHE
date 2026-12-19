module
public import FormalProof4FHE.TFHE.PBSRouteScore
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
variable {d c : ℕ}

open Circuit.Radius (missed base)
variable (f : Score)

def charge (os : List Op) (o : Op) := if f os o < 4096 then f os o else 0

def total : List Op → ℕ
  | [] => 0
  | o::os => total os + charge f os o

def accepts (limit : ℕ) : List Op → Prop
  | [] => True
  | o::os => accepts limit os ∧ f os o ≤ limit

instance allow (limit : ℕ) (os : List Op) : Decidable (accepts f limit os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [accepts]
    exact instDecidableAnd

theorem total_le (limit : ℕ) (os : List Op) (h : accepts f limit os) :
    total f os ≤ os.length * limit := by
  induction os with
  | nil => simp [total]
  | cons o os ih =>
    rw [total,List.length_cons,Nat.succ_mul]
    apply Nat.add_le_add (ih h.1)
    rw [charge]
    split
    · exact h.2
    exact Nat.zero_le _

def covered (d : ℕ) (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ exceptional v.1 ∧ fault d bits t os o v ∧ (f os o < 4096 ∨ ¬ untested bits t os o v)

theorem covered_bound (hr : Rate d c) (hs : Sound n d c f) (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (covered bits t f d os o)) ≤
      ((charge f os o:ℝ)+c)/2^50 := by
  rw [charge]
  split
  next h =>
    refine (measureReal_mono ?_).trans (hs bits rows t os o h)
    exact fun _ hv => ⟨hv.1,hv.2.1⟩
  next h =>
    rw [Nat.cast_zero,zero_add]
    refine (measureReal_mono ?_).trans (hr bits rows t os o)
    exact fun _ hv => ⟨hv.1,hv.2.1,not_not.mp (hv.2.2.resolve_left h)⟩

def paidAny (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => paidAny d v os ∨ covered bits t f d os o v

theorem bill (hr : Rate d c) (hs : Sound n d c f) (os : List Op) :
    (stockLaw rows (n+1)).real {v | paidAny bits t f d v os} ≤
      ((total f os:ℝ) + os.length * (c:ℝ))/2^50 := by
  induction os with
  | nil => simp [paidAny,total]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans
      ((add_le_add ih (covered_bound bits rows t f hr hs os o)).trans ?_)
    rw [total,List.length_cons,Nat.cast_add,Nat.cast_succ]
    exact le_of_eq (by ring)

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
