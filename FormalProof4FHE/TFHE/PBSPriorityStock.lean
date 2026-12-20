module
public import FormalProof4FHE.TFHE.PBSPriorityTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
variable {n : ℕ} (k : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => stockLaw rows (n+1)
local notation "I" => Signed.interrupted bits t

def shortage (os : List Op) (v : Batch (n+1)) :=
  deficient k (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os v.2.2

def late (os : List Op) (p o : Op) (v : Batch (n+1)) :=
  fires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os p o (blocked k (os.length+1)) v.2.2

def toll (m : ℕ) := Real.sqrt (expense (spanSize k m))

theorem shortage_bound (os : List Op) (hl : Fiber.linked os) (hm : k+2 ≤ os.length) :
    (μ).real (Set.ofPred (shortage k bits t os)) ≤ charge k os.length := by
  apply Gates.average _ _ (charge_nonneg _ _ hm)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => shortage k bits t os (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (charge_nonneg _ _ hm)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact deficit k (secret q) t (Circuit.inputs bits q (m,e)) x os hm hl

theorem late_bound (hk : k ≤ 2758) (os : List Op) (p o : Op) (h : readsLast o) :
    (μ).real (Set.ofPred (late k bits t os p o)) ≤ toll k (os.length+1) := by
  apply Gates.average _ _ (Real.sqrt_nonneg _)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => late k bits t os p o (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (Real.sqrt_nonneg _)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact Real.le_sqrt_of_sq_le (squared (secret q) t (Circuit.inputs bits q (m,e)) os p o x
    (tall k _ hk) h (by unfold spanSize;positivity))
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
