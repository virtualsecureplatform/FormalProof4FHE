module
public import FormalProof4FHE.TFHE.PBSCascadeRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable {n a k l : ℕ} {v : ℚ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => stockLaw rows (n+1)
local notation "I" => Signed.interrupted bits t
local notation "H" => Priority.problem k bits t
variable (hc : admissible a l v) (hk : k ≤ 2607)

def later (k : ℕ) (os : List Op) (o : Op) (b : Batch (n+1)) :=
  stops k (secret b.1) t (Circuit.inputs bits b.1 b.2.1) os o b.2.2

include hc hk in
theorem shortage (os : List Op) (hl : route a os) (hm : l ≤ os.length) :
    (μ).real (Set.ofPred (Priority.shortage k bits t os)) ≤ reserve (k-1) v := by
  have hv : 0 ≤ v := zero_le_one.trans (of_decide_eq_true hc).2.2.1
  apply Gates.average _ _ (reserve_nn _ _ hv)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq
    (p := fun z => Priority.shortage k bits t os (q,z)) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (reserve_nn _ _ hv)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (probability a (k-1) (secret q) t (Circuit.inputs bits q (m,e)) x
    hc (by omega) os hm hl)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ => monoFlag ?_
  intro hz
  exact ⟨hz.1,Nat.le_sub_one_of_lt hz.2⟩

include hc hk in
theorem later_bound (os : List Op) (p o : Op) (hl : route a (p::os))
    (hm : l ≤ os.length+1) (h : readsLast o) :
    (μ).real (Set.ofPred (later bits t k (p::os) o)) ≤ cost k v (os.length+1) := by
  apply Gates.average _ _ (cost_nn _ _ _)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq
    (p := fun z => later bits t k (p::os) o (q,z)) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (cost_nn _ _ _)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact applied a k (secret q) t (Circuit.inputs bits q (m,e)) x os p o v hc hk hm hl h
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
