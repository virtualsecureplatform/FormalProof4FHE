module
public import FormalProof4FHE.TFHE.PBSBranchBill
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

def firstOpen (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => firstOpen v os ∨
      (4096 ≤ f os o ∧ ¬ missed bits t 55 v os ∧ FourStep.miss 55 bits t os o v ∧
        unseen bits t os o v ∧ atGate bits t 55 gap os o v)

def residual (os : List Op) (v : Batch (n+1)) :=
  ¬ base os v ∧ firstOpen bits t f v os

theorem split_miss (v : Batch (n+1)) (os : List Op) (hb : ¬ base os v)
    (hm : missed bits t 55 v os) : somePaid bits t f v os ∨ firstOpen bits t f v os := by
  induction os with
  | nil => exact False.elim hm
  | cons o os ih =>
    obtain ⟨hk,hi⟩ := not_or.mp hb
    have he := not_not.mp hi
    by_cases hp : missed bits t 55 v os
    · exact (ih (not_or.mpr ⟨hk,not_not.mpr he.1⟩) hp).imp Or.inl Or.inl
    have hf := FourStep.first bits t (by decide) (by decide) v os o hp hm he
    by_cases hu : f os o < 4096
    · exact .inl (.inr ⟨hk,hf,.inl hu⟩)
    rcases split_gate bits t 55 os o v hk hf with ht|ht
    · exact .inl (.inr ⟨hk,hf,.inr ht⟩)
    exact .inr (.inr ⟨le_of_not_gt hu,hp,hf,novel bits t os o v hp hf,ht⟩)

def price (os : List Op) : ℝ :=
  1/2^44 + 1/2^630 + os.length * (1/2^79) + (total f os:ℝ)/2^50

theorem arbitrary (hf : priced n 55 f) (os : List Op) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      price f os + (stockLaw rows (n+1)).real (Set.ofPred (residual bits t f os)) := by
  have hh := (measureReal_union_le _ _).trans
    (add_le_add (Radius.base_bound rows os) (bill bits rows t f hf os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hh le_rfl))
  intro v hv
  by_cases hb : base os v
  · exact .inl (.inl hb)
  exact (split_miss bits t f v os hb hv).imp (fun h => .inr h) (fun h => ⟨hb,h⟩)

theorem closed (limit : ℕ) (hl : limit < 4096) (os : List Op)
    (ha : Route.accepts f limit os) (v : Batch (n+1)) : ¬ firstOpen bits t f v os := by
  induction os with
  | nil => exact id
  | cons o os ih =>
    rw [firstOpen]
    exact not_or.mpr ⟨ih ha.1,fun h => not_le.mpr (ha.2.trans_lt hl) h.1⟩

theorem certified (hf : priced n 55 f) (limit : ℕ) (hl : limit < 4096) (os : List Op)
    (ha : Route.accepts f limit os) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ price f os := by
  have he : Set.ofPred (residual bits t f os) = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => closed bits t f limit hl os ha v hv.2
  simpa only [he,measureReal_empty,add_zero] using arbitrary bits rows t f hf os

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
