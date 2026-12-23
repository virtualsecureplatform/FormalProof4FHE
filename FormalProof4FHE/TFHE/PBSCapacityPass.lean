module
public import FormalProof4FHE.TFHE.PBSCapacityTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (v : Batch (n+1))

theorem mobile (os : List Op) (o : Op) (h : linked (o::os))
    (hv : FourStep.verified bits t os o v) :
    Signed.mobile (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os o v.2.2 := by
  let f := Circuit.inputs bits v.1 v.2.1
  let a := ordered o
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) =
      tree f os a.2 := by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have hs : Stride.Shiftable (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 (tree f os a.1)
      (second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2)) v.2.2.2.1) := hv.1
  rw [he] at hs
  have hh := (current_iff (secret v.1) t f v.2.2 os _ (linked_ordered os o h)).mp hs
  rwa [Signed.mobile,plan,ordered_query] at hh

open Classical in
def passed : List Op → ℕ
  | [] => 0
  | o::os => (if FourStep.verified bits t os o v then 1 else 0) + passed os

def answers (os : List Op) := prior (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os

theorem passed_le (os : List Op) (h : linked os) :
    passed bits t v os ≤ count Stride.Shiftable (answers bits t v os) := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [passed,answers,prior,count]
    apply Nat.add_le_add _ (ih h.2)
    split
    next hv =>
      have he : Stride.Shiftable ⟨answers bits t v os,
          request (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os o⟩ :=
        mobile bits t v os o h hv
      unfold answers at he
      rw [ite_eq_left he]
    exact Nat.zero_le _

theorem maximum (os : List Op) (h : linked os) : passed bits t v os ≤ 6304 :=
  (passed_le bits t v os h).trans (max_shifts _)

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
