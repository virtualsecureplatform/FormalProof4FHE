module
public import FormalProof4FHE.TFHE.PBSMirrorStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
open Coupled (accurate fault)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem strong66 : total 36 66 ≤ 687/2^50 := by
  have ht : 0 ≤ Address.bill 45 := by unfold Address.bill; positivity
  have hb : (1:ℚ)/2^66 + outputCost 66 50 ≤ 687/2^50 := by decide +kernel
  have he := (Rat.cast_le (K := ℝ)).mpr hb
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_ofNat] at he
  exact (add_le_add address42 ((le_add_of_nonneg_left
    (mul_nonneg (show (0:ℝ) ≤ 2^23 by positivity) ht)).trans
      (billed 66 50 (by decide +kernel)))).trans he

theorem seen (d : ℕ) (os : List Op) (o : Op) (v : Batch (n+1))
    (h : fault d bits t os o v) (ht : ¬Signed.interrupted bits t (o::os) v) :
    Branch.atGate bits t d (accepted 42) os o v := by
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) = tree f os a.2 :=
    by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have hs := Coupled.swap_fault d bits t os o v h
  simp only [fault,accurate,eval_tree] at hs
  unfold a f at he
  refine ⟨hs.1,?_,?_,FourStep.cleared bits t os o v ht⟩
  · rw [he]
    exact hs.2.1
  rw [he]
  exact hs.2.2

theorem ordinary (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ fault 66 bits t os o v} ≤
      (2^(Cone.distinct n (o::os)).length-1)/2^637 + 687/2^50 := by
  obtain ⟨ps,p,hp,hl,he⟩ := Chronology.reduce n 66 os o
  have hh := (measureReal_union_le _ _).trans
    (add_le_add (Chronology.rank_bound bits rows t (p::ps) hp)
      (incident bits rows t 66 ps p (by decide) use42))
  refine (measureReal_mono ?_).trans (hh.trans ?_)
  · exact fun v hv => or_iff_not_imp_left.mpr fun hb => ⟨hv.1,seen bits t 66 ps p v
      (he bits t v hv.2) (fun hh => hb fun hi => hh (shifts t _ _ _ _ hi))⟩
  exact add_le_add (div_le_div_of_nonneg_right
    (sub_le_sub (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hl) le_rfl)
    (by positivity)) strong66
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
