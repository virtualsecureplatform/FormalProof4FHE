module
public import FormalProof4FHE.TFHE.PBSPivotSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Slide
open Branch (locked)

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Route (pullAt pull_spec)

theorem via_bound (os : List Op) (o : Op) (i : ℕ) (hi : Slide.ready os i)
    (ho : readsLast (relocate i o)) (hn : os.length ≤ 4932) :
    (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤
      (stockLaw rows (n+1)).real (Set.ofPred (locked bits t (pullAt os i).2 (pullAt os i).1)) +
        1/2^57 := by
  obtain ⟨hp,hl⟩ := pull_spec os i hi
  have hh := Pivot.block_bound bits rows t (pullAt os i).2 (pullAt os i).1 _ ho (hl.le.trans hn)
  exact (measureReal_mono (fun v hv => Branch.via bits t hp o v hv)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hh))


/-- Search backward along a path of unconsumed registers. Both
branches remain available when the first choice fails. -/
def reach (n : ℕ) : ℕ → List Op → Op → Bool
  | 0,_,_ => false
  | fuel+1,os,o =>
    if firstRead n os o then true else
      let leg := fun i =>
        if Slide.ready os i then reach n fuel (pullAt os i).2 (pullAt os i).1 else false
      leg o.1 || leg o.2

def allowance (k : ℕ) : ℝ := k * (1/2^57)

theorem seek_bound (fuel : ℕ) (os : List Op) (o : Op)
    (hn : os.length ≤ 4932) (hc : reach n fuel os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤ allowance (os.length+1) := by
  induction fuel generalizing os o with
  | zero => simp [reach] at hc
  | succ fuel ih =>
    rw [reach] at hc
    split at hc
    next hr =>
      refine (source_bound bits rows t os o hr hn).trans ?_
      rw [allowance,Nat.cast_add,Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) os.length]
    next =>
      let leg := fun i =>
        if Slide.ready os i then reach n fuel (pullAt os i).2 (pullAt os i).1 else false
      have step (i : ℕ) (hi : readsLast (relocate i o)) (hk : leg i) :
          (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤ allowance (os.length+1) := by
        unfold leg at hk
        split at hk
        next h =>
          have hl := (pull_spec os i h).2
          have hh := ih (pullAt os i).2 (pullAt os i).1 (by omega) hk
          rw [hl] at hh
          refine (via_bound bits rows t os o i h hi hn).trans ((add_le_add hh le_rfl).trans ?_)
          unfold allowance
          rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        contradiction
      change (leg o.1 || leg o.2) = true at hc
      rcases Bool.or_eq_true_iff.mp hc with ha|hb
      · exact step _ (.inl (by simp [relocate,liftIndex])) ha
      exact step _ (.inr (by simp [relocate,liftIndex])) hb

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
