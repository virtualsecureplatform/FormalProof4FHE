module
public import FormalProof4FHE.TFHE.PBSLoggedSequence
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op)
local notation "S" => setup k
local notation "E" => errors k

theorem real_step (bs : List Op) (W : SwitchMasks) :
    safe t d k v f (o::bs) (played t k f (o::bs) W) ↔
      Hybrid.keep t d k v f o W ∧
      safe t d k (Hybrid.update v o) (Hybrid.step t k f o W) bs
        (played t k (Hybrid.step t k f o W) bs W) := by
  have h := split t d k v f o bs (fun _ c => mask S E c W)
  simp only [accepts_actual,actual] at h
  exact h

theorem correct (bs : List Op) (W : SwitchMasks)
    (h : safe t d k v f bs (played t k f bs W)) :
    ¬ Hybrid.fails t d k v f bs.reverse W := by
  induction bs generalizing v f with
  | nil => simp [Hybrid.fails]
  | cons o bs ih =>
    rw [real_step] at h
    rw [List.reverse_cons,Hybrid.split]
    exact not_or.mpr ⟨not_not.mpr h.1.2,ih _ _ h.2⟩

/-- An exact shared-key comparison for a fixed input, secret, ring
table and error words, with only the switch tape averaged here. -/
theorem comparison (os : List Op) {δ : ℝ} (hδ : 0 ≤ δ) :
    risk t d k v f os +
      (𝔼 z, flag (safe t d k v f os.reverse (sample t k f os.reverse z) ∧
        covered t k f os.reverse δ (sample t k f os.reverse z))) ≤
      1 + 630*(4096^os.length * δ) := by
  let P := fun y => safe t d k v f os.reverse y ∧ covered t k f os.reverse δ y
  have ht := ColumnLaw.compare S E (plan t k f os.reverse) P
    (prior t k f os.reverse) hδ fun _ h => h.2
  have hh : risk t d k v f os + (𝔼 W, flag (P (played t k f os.reverse W))) ≤ 1 := by
    rw [risk,←Finset.expect_add_distrib]
    apply Finset.expect_le Finset.univ_nonempty
    intro W _
    by_cases hp : P (played t k f os.reverse W)
    · have hn := correct t d k v f os.reverse W hp.1
      rw [List.reverse_reverse] at hn
      rw [flag_true hp,flag_false hn,zero_add]
    rw [flag_false hp,add_zero]
    unfold flag;split <;> norm_num
  refine (add_le_add le_rfl ht).trans ?_
  rw [←add_assoc]
  refine add_le_add hh ?_
  rw [List.length_reverse]
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
