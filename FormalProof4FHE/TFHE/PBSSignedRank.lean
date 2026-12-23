module
public import FormalProof4FHE.TFHE.PBSSignedAvg
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def clear (s : Setup stock) (input : ℕ → Cipher) (w : Sample) : List Op → Prop
  | [] => True
  | o::os => mobile s t input os o w ∧ clear s input w os

def interrupted (os : List Op) (v : Batch (n+1)) :=
  ¬ clear t (secret v.1) (Circuit.inputs bits v.1 v.2.1) v.2.2 os

def obstructed (os : List Op) (p o : Op) (v : Batch (n+1)) :=
  blocked (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os p o v.2.2

theorem block_bound (os : List Op) (p o : Op) (h : readsLast o) :
    (stockLaw rows (n+1)).real (Set.ofPred (obstructed bits t os p o)) ≤ 2^(os.length+1)/2^2543 := by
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
  exact blocked_average (secret q) t (Circuit.inputs bits q (m,e)) os p o x h


theorem entry (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (interrupted bits t [o])) ≤ 1/2^80 := by
  refine (measureReal_mono ?_).trans (Fiber.entry_bound bits rows t o)
  intro v h hi
  exact h ⟨Stride.of_free _ hi.1,trivial⟩

theorem split (os : List Op) (p o : Op) (v : Batch (n+1))
    (h : interrupted bits t (o::p::os) v) :
    interrupted bits t (p::os) v ∨ obstructed bits t os p o v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hi := not_not.mp (show ¬ ¬ clear _ _ _ _ _ from hn)
  exact ⟨hi.1,fun hf => h ⟨hf,hi⟩⟩

/-- Keep the geometric dependence on the length instead of using a
single worst-case bound on every step of the computation. -/
theorem interrupted_bound (os : List Op) (h : Fiber.linked os) :
    (stockLaw rows (n+1)).real (Set.ofPred (interrupted bits t os)) ≤
      1/2^80 + 2^os.length/2^2543 := by
  induction os with
  | nil =>
    have he : Set.ofPred (interrupted bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hh => hh trivial
    rw [he,measureReal_empty]
    positivity
  | cons o os ih =>
    rw [Fiber.linked] at h
    cases os with
    | nil => exact (entry bits rows t o).trans (le_add_of_nonneg_right (by positivity))
    | cons p os =>
      have hl := h.1.resolve_left (List.cons_ne_nil _ _)
      refine (measureReal_mono (fun v hv => Signed.split bits t os p o v hv)).trans
        ((measureReal_union_le _ _).trans ((add_le_add (ih h.2)
          (block_bound bits rows t os p o hl)).trans ?_))
      simp only [List.length_cons]
      rw [pow_succ (2:ℝ) (os.length+1)]
      exact le_of_eq (by ring)

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
