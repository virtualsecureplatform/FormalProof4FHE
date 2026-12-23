module
public import FormalProof4FHE.TFHE.PBSFourStepApply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Circuit
open Circuit.Radius (missed base)
set_option exponentiation.threshold 8192
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def paidAny (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => paidAny d v os ∨ paidHere d bits t os o v

theorem paid_bound (hr : Rate d c) (os : List Op) :
    (stockLaw rows (n+1)).real {v | paidAny bits t d v os} ≤
      os.length * (c:ℝ)/2^50 := by
  induction os with
  | nil => simp [paidAny]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans ((add_le_add ih (hr bits rows t os o)).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem case_split (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (v : Batch (n+1))
    (hm : missed bits t d v os) (hb : ¬ base os v) (hp : ¬ Signed.interrupted bits t os v) :
    paidAny bits t d v os := by
  induction os with
  | nil => exact False.elim hm
  | cons o os ih =>
    obtain ⟨hk,hi⟩ := not_or.mp hb
    have ht := not_not.mp hi
    by_cases hu : missed bits t d v os
    · left
      exact ih hu (not_or.mpr ⟨hk,not_not.mpr ht.1⟩) (fun h => hp fun hh => h hh.2)
    exact .inr ⟨hk,first bits t h₀ hd v os o hu hm ht,cleared bits t os o v hp⟩

theorem joint (h₀ : 55 ≤ d) (hd : d ≤ 256) (hr : Rate d c) (os : List Op)
    (hc : Fiber.linked os) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) + 1/2^80 +
        2^os.length/2^2543 + os.length * (c:ℝ)/2^50 := by
  have hh := (measureReal_union_le _ _).trans (add_le_add
    (Signed.interrupted_bound bits rows t _ hc) (paid_bound bits rows t hr os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (Radius.base_bound rows os) hh).trans (le_of_eq (by ring))))
  exact fun v hv => or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun hp =>
    case_split bits t h₀ hd os v hv hb hp

theorem linked_local (hr : Rate d c) (os : List Op) (o : Op) (h : Fiber.linked (o::os)) :
    (stockLaw rows (n+1)).real {v | ¬ exceptional v.1 ∧ miss d bits t os o v} ≤
      1/2^80 + 2^(o::os).length/2^2543 + (c:ℝ)/2^50 := by
  have hb := (measureReal_union_le _ _).trans
    (add_le_add (Signed.interrupted_bound bits rows t _ h) (hr bits rows t os o))
  refine (measureReal_mono ?_).trans hb
  exact fun v hv => or_iff_not_imp_left.mpr fun hn => ⟨hv.1,hv.2,cleared bits t os o v hn⟩

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
