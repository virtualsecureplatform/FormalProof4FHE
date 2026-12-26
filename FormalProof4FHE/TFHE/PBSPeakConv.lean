module
public import FormalProof4FHE.TFHE.PBSPeakCenter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Peak
open Triple.Dormant
theorem smooth (r : ℕ) {c : ℤ} {f : ℤ → ℕ} (h : centered c f) :
    centered (c+r) (window r f) := by
  refine centered_of_step _ _ (reflect r h) (fun x hx => ?_)
  have hc : f (x-r) ≤ f (x+1) := h _ _ (by omega)
  unfold window
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (n := r) (f := fun i => f (x+1-i.val))]
  simp only [Fin.val_last,Fin.val_castSucc,Fin.val_zero,Fin.val_succ,Nat.cast_zero,sub_zero,
    Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]
  rw [add_comm (f (x+1))]
  exact Nat.add_le_add_left hc _

abbrev Box (n : ℕ) := Fin n → Fin 32
def total {n : ℕ} (v : Box n) := ∑ i, (v i).val

def count (n : ℕ) (x : ℤ) : ℕ :=
  ∑ v : Box n, if (total v:ℤ) = x then 1 else 0

theorem recur (n : ℕ) : count (n+1) = window 31 (count n) := by
  funext x
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin 32)
  let f (v : Box (n+1)) : ℕ := if (total v:ℤ) = x then 1 else 0
  change (∑ v, f v) = _
  rw [←Equiv.sum_comp e f,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
  have he : total (e (b,v)) = b.val + total v := by
    rw [total,Fin.sum_univ_succ]
    simp [e,total]
  simp only [f,he,Nat.cast_add]
  split_ifs <;> omega

theorem mode (n : ℕ) : centered (31*n) (count n) := by
  induction n with
  | zero =>
    intro x y he
    simp only [count,total,Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero] at *
    split_ifs <;> simp_all
    omega
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,recur]
    exact smooth _ ih
end Circuit.Peak
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
