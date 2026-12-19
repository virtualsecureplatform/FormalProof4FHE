module
public import FormalProof4FHE.TFHE.PBSFiberStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def paidHere (os : List Op) (o : Op) (v : Batch (n+1)) :=
  Layer.failedHere bits t os o v ∧
    test (secret v.1) t (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1) os o v.2.2

theorem paid_bound (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (paidHere bits t os o)) ≤ 1/2^45 := by
  let f := Shared.Circuit.source bits
  let a := ordered o
  let A := fun i => fun (k : Secret) (m : Inputs (n+1)) => tree (Circuit.inputs bits k m) os i
  let P := fun v : Batch (n+1) =>
    Aggregate.paid (secret v.1) t (A a.1 v.1 v.2.1) (A a.2 v.1 v.2.1)
      (logic f os a.1) (logic f os a.2) (decide (a.1 = a.2)) 48 v.2.2
  have hu : (stockLaw rows (n+1)).real {v | ¬ exceptional v.1 ∧ P v} ≤ 1/2^45 := by
    refine le_trans (Aggregate.mixture _ P (m := 1) (by norm_num) ?_) (by rw [one_mul])
    intro k hk c hc hd hl
    rw [one_mul]
    apply Gates.average _ _ (Aggregate.positive_cost c)
    intro m
    have ht := Aggregate.local_bound (secret k) t (A a.1 k m) (A a.2 k m)
      (logic f os a.1) (logic f os a.2) c (decide (a.1 = a.2)) rows hc hl
      (not_not.mp (not_or.mp hk).1) (not_not.mp (not_or.mp hk).2)
    rw [hd] at ht
    exact ht
  refine (measureReal_mono ?_).trans hu
  intro v hv
  refine ⟨hv.1.1,(Aggregate.raw_eq48 _ t f (Circuit.inputs bits v.1 v.2.1) os a v.2.2).mp ?_⟩
  exact ⟨Aggregate.sort_fault _ _ _ _ _ _ _ hv.1.2,hv.2⟩


def localMiss (os : List Op) (o : Op) (v : Batch (n+1)) :=
  Aggregate.fault (secret v.1) t (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) os o v.2.2

theorem local_split (os : List Op) (o : Op) (v : Batch (n+1))
    (h : localMiss bits t os o v) :
    (exceptional v.1 ∨ broke bits t (o::os) v) ∨ paidHere bits t os o v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨hk,hp⟩ := not_or.mp hn
  have hi := not_not.mp (show ¬ ¬ History.independent _ from hp)
  rw [prior,History.independent] at hi
  exact ⟨⟨hk,h⟩,tested_of_pivot _ _ _ _ _ os o hi.2 hi.1⟩

/-- Failure of this gate with both operands inside 1/42, under
the full primitive law. The output target is strictly 1/48. -/
theorem local40 (os : List Op) (o : Op) (h : linked (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (localMiss bits t os o)) ≤ 1/2^40 := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hh := (measureReal_union_le _ _).trans (add_le_add hk (rank_bound bits rows t _ h hn))
  refine (measureReal_mono (fun v hv => local_split bits t os o v hv)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hh (paid_bound bits rows t os o)).trans ?_))
  have hl : ((o::os).length:ℝ) ≤ 847 := by exact_mod_cast hn
  linarith

theorem used29 (os : List Op) (h : linked os) (hn : os.length ≤ 29) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ 1/2^40 := by
  have hg : (os.length:ℝ) ≤ 29 := by exact_mod_cast hn
  exact (linked_bound bits rows t os h (by omega)).trans (by linarith)

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
