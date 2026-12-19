module
public import FormalProof4FHE.TFHE.PBSRadiusRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Radius
open Double Triple.Dormant Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def base (os : List Op) (v : Batch (n+1)) :=
  exceptional v.1 ∨ ¬ safeInputs v os

theorem input_bound (os : List Op) :
    (stockLaw rows (n+1)).real {v | ¬ safeInputs v os} ≤ os.length * (1/2^79) := by
  induction os with
  | nil => simp [safeInputs]
  | cons o os ih =>
    have hr := (measureReal_union_le _ _).trans (add_le_add
      (read_bound (n := n) rows os o.1) (read_bound (n := n) rows os o.2))
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih hr).trans ?_))
    · intro v hv
      exact or_iff_not_imp_right.mpr fun hn hs => hv ⟨hs,not_or.mp hn⟩
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem base_bound (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (base os)) ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  exact (measureReal_union_le _ _).trans (add_le_add hk (input_bound rows os))

def testedMiss (d : ℕ) (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => testedMiss d v os ∨ paidHere d bits t os o v

theorem tested_bound (hr : Rate d c) (os : List Op) :
    (stockLaw rows (n+1)).real {v | testedMiss bits t d v os} ≤
      os.length * (c:ℝ)/2^50 := by
  induction os with
  | nil => simp [testedMiss]
  | cons o os ih =>
    refine (measureReal_union_le _ _).trans ((add_le_add ih (hr bits rows t os o)).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem split_miss (h₀ : 42 ≤ d) (hd : d ≤ 256) (os : List Op) (v : Batch (n+1))
    (hm : missed bits t d v os) (hb : ¬ base os v) (hp : ¬ Fiber.broke bits t os v) :
    testedMiss bits t d v os := by
  induction os with
  | nil => exact False.elim hm
  | cons o os ih =>
    obtain ⟨hk,hi⟩ := not_or.mp hb
    have ht := not_not.mp hi
    by_cases hu : missed bits t d v os
    · left
      exact ih hu (not_or.mpr ⟨hk,not_not.mpr ht.1⟩) (fun h => hp fun hh => h hh.2)
    right
    exact (Coupled.split d bits t os o v hk (first bits t h₀ hd v os o hu hm ht)).resolve_left hp

theorem joint (h₀ : 42 ≤ d) (hd : d ≤ 256) (hr : Rate d c) (os : List Op)
    (hc : Slide.check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79 + ((c:ℝ)+1)/2^50) := by
  have hh := (measureReal_union_le _ _).trans (add_le_add
    (Slide.rank_bound bits rows t _ hc hn) (tested_bound bits rows t hr os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (base_bound rows os) hh).trans (le_of_eq (by ring))))
  exact fun v hv => or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun hp =>
    split_miss bits t h₀ hd os v hv hb hp

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
