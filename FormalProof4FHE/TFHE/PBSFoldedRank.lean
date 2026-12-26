module
public import FormalProof4FHE.TFHE.PBSFoldedRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
open Signed (interrupted obstructed entry)
set_option exponentiation.threshold 8192

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem block_bound (os : List Op) (p o : Op) (h : readsLast o) :
    (stockLaw rows (n+1)).real (Set.ofPred (obstructed bits t os p o)) ≤ price (os.length+1) := by
  apply Gates.average _ _ (positive _).le
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => obstructed bits t os p o (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (positive _).le
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact blocked_average (secret q) t (Circuit.inputs bits q (m,e)) os p o x h


/-- Sum the charges in chronological order. Only the last few
possible interruptions are charged at a rate near the final one. -/
theorem interrupted_bound (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (interrupted bits t os)) ≤ risk os.length := by
  induction os with
  | nil =>
    have he : Set.ofPred (interrupted bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hh => hh trivial
    rw [he,measureReal_empty]
    exact le_trans (by norm_num) (basic _)
  | cons o os ih =>
    rw [Fiber.linked] at h
    cases os with
    | nil => exact (Signed.entry bits rows t o).trans (basic _)
    | cons p os =>
      have hl := h.1.resolve_left (List.cons_ne_nil _ _)
      refine (measureReal_mono (fun v hv => Signed.split bits t os p o v hv)).trans
        ((measureReal_union_le _ _).trans ((add_le_add
          (ih h.2 (by simp only [List.length_cons] at hn ⊢;omega))
          (block_bound bits rows t os p o hl)).trans_eq ?_))
      exact geometric (g := os.length+1) (by omega) (by simp only [List.length_cons] at hn;omega)
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
