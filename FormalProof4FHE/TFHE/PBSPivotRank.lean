module
public import FormalProof4FHE.TFHE.PBSPivotAvg
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Signed (interrupted obstructed entry)
set_option exponentiation.threshold 8192

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem block_bound (os : List Op) (p o : Op) (h : readsLast o) (hn : os.length+1 ≤ 4932) :
    (stockLaw rows (n+1)).real (Set.ofPred (obstructed bits t os p o)) ≤ 1/2^57 := by
  apply Gates.average _ _ (by positivity)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => obstructed bits t os p o (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact blocked_average (secret q) t (Circuit.inputs bits q (m,e)) os p o x h hn


theorem interrupted_bound (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (interrupted bits t os)) ≤
      os.length * (1/2^57) := by
  induction os with
  | nil =>
    have he : Set.ofPred (interrupted bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hh => hh trivial
    rw [he,measureReal_empty]
    positivity
  | cons o os ih =>
    rw [Fiber.linked] at h
    cases os with
    | nil => exact (Signed.entry bits rows t o).trans (by norm_num)
    | cons p os =>
      have hl := h.1.resolve_left (List.cons_ne_nil _ _)
      refine (measureReal_mono (fun v hv => Signed.split bits t os p o v hv)).trans
        ((measureReal_union_le _ _).trans ((add_le_add (ih h.2 (by simp only [List.length_cons] at hn ⊢;omega))
          (block_bound bits rows t os p o hl (by simp only [List.length_cons] at hn ⊢;omega))).trans ?_))
      simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,le_refl]

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
