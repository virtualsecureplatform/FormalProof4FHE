module
public import FormalProof4FHE.TFHE.PBSPreciseDot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Engine
variable {ι : Type*} [DecidableEq ι] (f : Arithmetic) (x y : ι → ℂ)

theorem dot_total (l : List ι) (h : l.Nodup) :
    ‖f.dot x y l - ∑ i ∈ l.toFinset, x i*y i‖ ≤
      dotRate l.length * ∑ i ∈ l.toFinset, ‖x i‖*‖y i‖ := by
  induction l with
  | nil => simp [dot]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    specialize ih hl
    let a := ∑ j ∈ l.toFinset, x j*y j
    let b := ∑ j ∈ l.toFinset, ‖x j‖*‖y j‖
    let v := f.dot x y l
    have hv : ‖v‖ ≤ (1+dotRate l.length)*b := by
      have ha : ‖a‖ ≤ b := by
        simpa only [norm_mul] using norm_sum_le l.toFinset (fun j => x j*y j)
      refine (norm_le_norm_sub_add v a).trans ((add_le_add ih ha).trans_eq ?_)
      unfold b
      ring
    have hnot : i ∉ l.toFinset := by simpa using hi
    rw [List.toFinset_cons, Finset.sum_insert hnot, Finset.sum_insert hnot,
      List.length_cons, add_comm (x i*y i)]
    have he := norm_sub_le_norm_sub_add_norm_sub (f.dot x y (i::l)) (v+x i*y i) (a+x i*y i)
    rw [add_sub_add_right_eq_sub] at he
    refine he.trans ((add_le_add (step_error f x y i l) ih).trans ?_)
    have hp := mul_le_mul_of_nonneg_left hv u_pos.le
    have ht := mul_le_mul_of_nonneg_right (dot_floor (l.length+1))
      (show 0 ≤ ‖x i‖ * ‖y i‖ by positivity)
    unfold v b at hp
    simp only [dotRate,pow_succ] at hp ht ⊢
    linarith only [hp,ht]

theorem six : dotRate 6 ≤ 12*u := by norm_num [dotRate,u]
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
