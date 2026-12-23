module
public import FormalProof4FHE.TFHE.PBSPreciseBase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def paidAny (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => paidAny d v os ∨ paidHere bits t d os o v

theorem paid_any (d : ℕ) (os : List Op) :
    (stockLaw rows (n+1)).real {v | paidAny bits t d v os} ≤
      os.length * total 36 d := by
  induction os with
  | nil => simp [paidAny]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans ((add_le_add ih (covered bits rows t d os o)).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem split_missed (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (v : Batch (n+1))
    (hm : Radius.missed bits t d v os) (hb : ¬ base os v) (hp : ¬ Signed.interrupted bits t os v) :
    paidAny bits t d v os := by
  induction os with
  | nil => exact False.elim hm
  | cons o os ih =>
    obtain ⟨hk,hi⟩ := not_or.mp hb
    have ht := not_not.mp hi
    by_cases hu : Radius.missed bits t d v os
    · left
      exact ih hu (not_or.mpr ⟨hk,not_not.mpr ht.1⟩) (fun h => hp fun hh => h hh.2)
    exact .inr ⟨not_not.mp hk,Mirror.seen bits t _ os o v
      (Branch.old_miss bits t os o v (FourStep.first bits t h₀ hd v os o hu hm ht)) hp⟩
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
