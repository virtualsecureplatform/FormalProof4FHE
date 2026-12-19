module
public import FormalProof4FHE.TFHE.PBSLeafTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (edge graph number)
variable (k : ℕ)

def accepts (n : ℕ) (os : List Op) :=
  (graph n os).Nodup ∧ tapered (graph n os).toFinset k

instance decAccepts (n : ℕ) (os : List Op) : Decidable (accepts k n os) :=
  by unfold accepts;infer_instance

theorem fresh_index (n : ℕ) (os : List Op) (o : Op) (h : accepts k n os)
    (hm : ∀ p ∈ graph n os, p.1 < (edge n os.length o).1) :
    accepts k n (o::os) := by
  let r := edge n os.length o
  have hn : r ∉ graph n os := fun hr => (lt_irrefl _) (hm _ hr)
  refine ⟨List.nodup_cons.mpr ⟨hn,h.1⟩,?_⟩
  rw [graph,List.toFinset_cons]
  intro p hp q hq he
  rcases Finset.mem_insert.mp hp with rfl|hp
  · rcases Finset.mem_insert.mp hq with rfl|hq
    · exact Or.inl rfl
    exact False.elim ((hm q (List.mem_toFinset.mp hq)).ne he.symm)
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact False.elim ((hm p (List.mem_toFinset.mp hp)).ne he)
  have hx := hm p (List.mem_toFinset.mp hp)
  rw [Finset.filter_insert,ite_eq_right (not_le.mpr hx)]
  exact h.2 p hp q hq he

/-- First compute u = NAND(x,y), then NAND(u,x) and NAND(u,y).
Each later step complements the older of the two arm outputs. -/
def arms : ℕ → List Op
  | 0 => [(1,3),(0,1),(0,1)]
  | m+1 => (1,1)::arms m

def join (m : ℕ) := (0,1)::arms m

theorem size (m : ℕ) : (arms m).length = 3+m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [arms,List.length_cons,ih];omega

theorem number_one (m : ℕ) : number 1 (3+m) 1 = 3+m := by
  rw [show 3+m = (1+m)+1+1 by omega,number,number]
  omega

theorem arms_edge (m : ℕ) : edge 1 (arms m).length (1,1) = (3+m,3+m) := by
  simp only [size,edge,number_one,ordered]
  split <;> rfl

theorem preceding (m : ℕ) : ∀ p ∈ graph 1 (arms m), p.1 < 3+m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    intro p hp
    rw [arms,graph,arms_edge,List.mem_cons] at hp
    rcases hp with rfl|hp
    · simp
    exact Nat.lt_succ_of_lt (ih p hp)

theorem arms_ok (m : ℕ) : accepts 3 1 (arms m) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    refine fresh_index _ _ _ _ ih ?_
    rw [arms_edge]
    exact preceding m

theorem join_ok (m : ℕ) : accepts 3 1 (join m) := by
  refine fresh_index _ _ _ _ (arms_ok m) ?_
  have he : number 1 (3+m) 0 = 4+m := by
    rw [show 3+m = (2+m)+1 by omega,number]
    omega
  intro p hp
  have hh := preceding m p hp
  simp only [size,edge,he,number_one,ordered]
  split <;> omega

theorem relax (m : ℕ) (hk : 3 ≤ k) : tapered (graph 1 (join m)).toFinset k :=
  fun p hp q hq he => ((join_ok m).2 p hp q hq he).imp_right (fun h => h.trans hk)
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
