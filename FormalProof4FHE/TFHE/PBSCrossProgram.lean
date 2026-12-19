module
public import FormalProof4FHE.TFHE.PBSCrossGraph
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def canon (a b : Fin (n+1)) : Edge (n+1) := if a ≤ b then (a,b) else (b,a)

def source (n : ℕ) (os : List Op) (j : ℕ) := Fin.ofNat (n+1) (j-os.length)

def edges (n : ℕ) : List Op → List (Edge (n+1))
  | [] => []
  | o::os => canon (source n os o.1) (source n os o.2) :: edges n os

theorem edges_sorted (n : ℕ) (os : List Op) : sorted (edges n os).toFinset := by
  induction os with
  | nil => simp [sorted,edges]
  | cons o os ih =>
    intro e he
    rw [edges,List.toFinset_cons,Finset.mem_insert] at he
    rcases he with rfl|ht
    · unfold canon
      split
      · assumption
      next h => exact le_of_not_ge h
    exact ih e ht

theorem edges_length (n : ℕ) (os : List Op) : (edges n os).length = os.length := by
  induction os <;> simp_all [edges]

instance inputsDec (os : List Op) : Decidable (onlyInputs os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [onlyInputs,direct]
    exact instDecidableAnd

def front (n : ℕ) (os : List Op) := onlyInputs os ∧ (edges n os).Nodup

instance frontDec (n : ℕ) (os : List Op) : Decidable (front n os) := by
  rw [front]
  infer_instance

theorem edge_eq (os : List Op) (o : Op) (v : Batch (n+1)) (h : direct os o) :
    request (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os o =
      Layer.first (secret v.1) bits v.2.1.2
        (canon (source n os o.1) (source n os o.2)) v.2.1.1 := by
  rw [request,eval_tree,eval_tree,raw_input _ _ _ h.1,raw_input _ _ _ h.2,run,run]
  rw [canon]
  split
  · rfl
  exact swap_query _ _

theorem prior_eq (os : List Op) (v : Batch (n+1)) (h : onlyInputs os) :
    prior (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os =
      (edges n os).map fun p => Layer.first (secret v.1) bits v.2.1.2 p v.2.1.1 := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [prior,edges,List.map_cons,ih h.2,edge_eq bits t os o v h.1]

theorem front_bound (os : List Op) (h : front n os) (hn : os.length ≤ 1094) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ 1/2^50 := by
  have hp : HasLaw (fun v : Batch (n+1) => v.2.1.1) (uniform (MasksIn (n+1)))
      (stockLaw rows (n+1)) :=
    (measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)).hasLaw
  have hb : (uniform (MasksIn (n+1))).real (Set.ofPred (bad (edges n os))) ≤ 1/2^50 := by
    rw [uniform_mean]
    exact bound _ (edges_sorted n os) (by rwa [edges_length])
  rw [← hp.measureReal_eq (p := bad (edges n os)) ((Set.to_countable _).measurableSet)] at hb
  refine (measureReal_mono ?_).trans hb
  intro v hv
  change broke bits t os v at hv
  rw [broke, Cross.prior_eq bits t os v h.1] at hv
  exact detect _ _ _ _ _ h.2 hv

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
