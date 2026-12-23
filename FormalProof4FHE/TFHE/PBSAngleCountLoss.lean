module
public import FormalProof4FHE.TFHE.PBSAngleCountRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Signed (interrupted)
def reserve (m : ℕ) := 1/2^80 + (discount:ℝ) * Leaf.balance m

theorem small (m : ℕ) : 1/2^80 ≤ reserve m :=
  le_add_of_nonneg_right (mul_nonneg positive.le (Parity.charge_nonneg _))

theorem growing : Monotone reserve := fun _ _ h =>
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Leaf.monotone h) positive.le)

theorem advance {g : ℕ} (hg : 1 ≤ g) (hh : g ≤ 5516) :
    reserve g + (discount:ℝ) * Folded.price g = reserve (g+1) := by
  rw [reserve,reserve,add_assoc,←mul_add]
  have h := Parity.step (m := g-1) (by omega)
  rw [Nat.sub_add_cancel hg] at h
  rw [Leaf.balance,h,Leaf.balance,Nat.add_sub_cancel]

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- Sum the charges in chronological order. Only the last few
possible interruptions are charged at a rate near the final one. -/
theorem interrupted_bound (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (interrupted bits t os)) ≤ reserve os.length := by
  induction os with
  | nil =>
    have he : Set.ofPred (interrupted bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hh => hh trivial
    rw [he,measureReal_empty]
    exact le_trans (by norm_num) (small _)
  | cons o os ih =>
    rw [Fiber.linked] at h
    cases os with
    | nil => exact (Signed.entry bits rows t o).trans (small _)
    | cons p os =>
      have hl := h.1.resolve_left (List.cons_ne_nil _ _)
      refine (measureReal_mono (fun v hv => Signed.split bits t os p o v hv)).trans
        ((measureReal_union_le _ _).trans ((add_le_add
          (ih h.2 (by simp only [List.length_cons] at hn ⊢;omega))
          (block_bound bits rows t os p o hl)).trans_eq ?_))
      exact advance (g := os.length+1) (by omega) (by simp only [List.length_cons] at hn;omega)
end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
