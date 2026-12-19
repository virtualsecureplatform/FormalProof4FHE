module
public import FormalProof4FHE.TFHE.PBSPivotReach
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Branch (locked absent)

def wire (n : ℕ) : List Op → ℕ → Bool
  | [],_ => true
  | p::os,0 => reach n (os.length+1) os p
  | _::os,i+1 => wire n os i

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem wire_bound (os : List Op) (i : ℕ)
    (hn : os.length ≤ 4210) (hc : wire n os i) :
    (stockLaw rows (n+1)).real (Set.ofPred (absent bits t os i)) ≤ allowance (os.length-i) := by
  induction os generalizing i with
  | nil =>
    have he : Set.ofPred (absent bits t [] i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h trivial
    rw [he,measureReal_empty]
    unfold allowance
    positivity
  | cons p os ih =>
    rw [List.length_cons] at hn ⊢
    cases i with
    | zero => exact seek_bound bits rows t _ os p (by omega) hc
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega) hc


def fits (n : ℕ) (os : List Op) (o : Op) : Prop :=
  os.length ≤ 4210 ∧ reach n (os.length+1) os o ∧ wire n os o.1 ∧ wire n os o.2

instance decFits (n : ℕ) (os : List Op) (o : Op) : Decidable (fits n os o) := by
  unfold fits
  infer_instance

/-- One path for this gate and one for each of the roots it reads.
Each of the three can traverse at most the program length. -/
theorem missing (os : List Op) (o : Op) (hc : fits n os (ordered o)) :
    (stockLaw rows (n+1)).real {v | ¬FourStep.verified bits t os o v} ≤
      3 * allowance (os.length+1) := by
  obtain ⟨hn,hh,hl,hr⟩ := hc
  have hb := (measureReal_union_le _ _).trans (add_le_add
    (wire_bound bits rows t os (ordered o).1 hn hl)
    (wire_bound bits rows t os (ordered o).2 hn hr))
  have hd := seek_bound bits rows t _ os (ordered o) hn hh
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add hb hd).trans ?_))
  · intro v hv
    exact (Branch.needs bits t os o v hv).imp id And.right
  have ha (i : ℕ) : ((os.length-i:ℕ):ℝ) ≤ os.length+1 := by exact_mod_cast (by omega : os.length-i ≤ os.length+1)
  unfold allowance
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ha (ordered o).1,ha (ordered o).2]

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
