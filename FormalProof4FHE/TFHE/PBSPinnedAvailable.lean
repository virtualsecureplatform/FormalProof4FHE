module
public import FormalProof4FHE.TFHE.PBSPinnedCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Hybrid (Registers)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
variable {ι : Type} (P : ι → ℕ)
open scoped Classical

theorem ready_unit {L : HistoryLog} {l : ℕ} {c : Cipher} (d : Direction)
    (hs : Nibble.silent L l d) (hu : IsUnit (coeff c d)) :
    ready P L l c := by
  refine ⟨fun _ => none,fun i => History.adjust 0 d (16^i.val),
    by simp [covers],by simp [Nibble.disjoint],by simp,?_,?_⟩
  · intro i j hj
    simp only [History.linear,Minor.zero,hs j hj,mul_zero,add_zero,
      reduceCtorEq,ite_false]
  intro i
  exact ⟨_,hu,by rw [History.linear,Minor.zero,zero_add]⟩

theorem known (b : Book) (h : full b.log os.length) (i : ℕ) :
    earlier P b os.length i := by
  intro hi
  let j := os.length-1-i
  have hj : j < os.length := by unfold j;omega
  obtain ⟨d,hd⟩ := h _ hj
  refine ready_unit P d (fun l hl => ?_) ?_
  · rw [hd _ (lt_trans hl hj),ite_eq_right (Ne.symm hl.ne)]
  change IsUnit (coeff (b.log j) d)
  rw [hd j hj,ite_eq_left rfl]
  exact isUnit_one

/-- A single adaptively selected cell handles the stride-16 criterion
on the actual prefix, for arbitrary operand indices. -/
theorem one (b : Book) (h : Nibble.available b os.length o) :
    within os o 1 b := by
  obtain ⟨w,hw⟩ := Nibble.possible b os.length o h
  let a := (w.map Fin.val).getD 0
  have ha : a < os.length+1 := by
    cases w with
    | none => exact Nat.zero_lt_succ _
    | some j => exact Nat.lt_succ_of_lt j.isLt
  let p : Choices os.length 1 := fun _ => ⟨a,ha⟩
  refine ⟨p,?_,known os _ b h.1 _,known os _ b h.1 _⟩
  refine (enabled_iff o _ _ _).mpr ⟨_,?_,hw⟩
  intro i j hij
  obtain ⟨_,ht⟩ := one_cell os.length w i j hij
  exact ⟨0,ht⟩
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
