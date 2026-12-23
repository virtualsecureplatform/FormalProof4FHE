module
public import FormalProof4FHE.TFHE.PBSPreciseStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem cost72 : total 36 72 ≤ 425/2^50 := by
  have h : outputCost 72 51 ≤ 425/2^50 := by decide +kernel
  exact (billed _ 51 (by decide +kernel)).trans (((Rat.cast_le (K := ℝ)).mpr h).trans (by norm_num))

theorem local_bound (os : List Op) (o : Op) {b : ℝ}
    (hu : (stockLaw rows (n+1)).real {v | ¬FourStep.verified bits t os o v} ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤
      1/2^630 + (b + 425/2^50) := by
  have hh := (measureReal_union_le _ _).trans
    (add_le_add hu ((covered bits rows t 72 os o).trans cost72))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (key_bound rows) hh))
  intro v hv
  refine or_iff_not_imp_left.mpr fun hk => or_iff_not_imp_left.mpr fun h₀ => ?_
  refine ⟨not_not.mp hk,?_⟩
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) = tree f os a.2 :=
    by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have hs := Coupled.swap_fault 72 bits t os o v hv
  simp only [fault,Coupled.accurate,eval_tree] at hs
  unfold a f at he
  refine ⟨hs.1,?_,?_,not_not.mp h₀⟩
  · rw [he]
    exact hs.2.1
  rw [he]
  exact hs.2.2

theorem via_shift (os : List Op) (o : Op) {b : ℝ}
    (hu : (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t (o::os))) ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤
      1/2^630 + (b + 425/2^50) :=
  local_bound bits rows t os o ((measureReal_mono fun v (hv : ¬FourStep.verified bits t os o v) =>
    show Signed.interrupted bits t (o::os) v from Classical.byContradiction fun h => hv (FourStep.cleared bits t os o v h)).trans hu)

theorem linked_local (os : List Op) (o : Op) (h : Fiber.linked (o::os))
    (hn : (o::os).length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤ 1/2^41 := by
  have hr := (Pivot.interrupted_bound bits rows t _ h hn).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) (by positivity))
  exact (via_shift bits rows t os o hr).trans (by norm_num)
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
