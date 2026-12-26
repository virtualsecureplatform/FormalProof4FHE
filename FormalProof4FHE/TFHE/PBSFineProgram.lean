module
public import FormalProof4FHE.TFHE.PBSFineAdaptive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

open Circuit
set_option exponentiation.threshold 8192

theorem law_bound (s : Setup stock) (t : Twiddles) (a b : Tree) (rows : RowLaws stock)
    (ha : ActiveKey s) :
    (law rows).real {w | event s t w.1 w.2.2 a b w.2.1} ≤ 1/2^62 := by
  rw [law,dist]
  have hp := measurePreserving_prodAssoc (uniform RingTape) (uniform SwitchMasks) (rowDist rows)
  rw [← hp.hasLaw.measureReal_eq (p := fun w => event s t w.1 w.2.2 a b w.2.1)
    ((Set.to_countable _).measurableSet),← uniform_prod]
  let P := fun (z : RingTape × SwitchMasks) r => event s t z.1 r a b z.2
  refine (Coupled.mean_left (rowDist rows) P).le.trans ?_
  apply Coupled.avg_flag (rowDist rows) P (by positivity)
  intro r
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact adaptive s t r a b ha

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- Energy in the actual programmable bootstrap, with the original
unsorted operands, at any address including a wrong lookup. -/
def excess (os : List Op) (o : Op) (v : Batch (n+1)) :=
  let s := secret v.1
  let w := v.2.2
  heavy (path s t w (request s t (Circuit.inputs bits v.1 v.2.1) w os o)) w.1

theorem actual (os : List Op) (o : Op) (v : Batch (n+1)) (h : excess bits t os o v)
    (hh : FourStep.verified bits t os o v) :
    let f := Circuit.inputs bits v.1 v.2.1
    event (secret v.1) t v.2.2.1 v.2.2.2.2 (tree f os (ordered o).1)
      (tree f os (ordered o).2) v.2.2.2.1 := by
  intro f
  let a := ordered o
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) =
      tree f os a.2 := by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have hs : Stride.Shiftable (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 (tree f os a.1)
      (second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2)) v.2.2.2.1) := hh.1
  rw [he] at hs
  refine ⟨hs,?_⟩
  rw [current,Fiber.query_eq,Capacity.ordered_query]
  exact h

theorem checked (os : List Op) (o : Op) :
    (stockLaw rows (n+1)).real {v | ActiveKey (secret v.1) ∧ FourStep.verified bits t os o v ∧
      excess bits t os o v} ≤ 1/2^62 := by
  apply Gates.average _ _ (by positivity)
  intro k
  by_cases ha : ActiveKey (secret k)
  · apply Gates.average _ _ (by positivity)
    intro m
    let f := Circuit.inputs bits k m
    refine (measureReal_mono ?_).trans (law_bound (secret k) t
      (tree f os (ordered o).1) (tree f os (ordered o).2) rows ha)
    exact fun w hw => actual bits t os o (k,m,w) hw.2.2 hw.2.1
  simp [ha]

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
