module
public import FormalProof4FHE.TFHE.PBSExpansionFront
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

theorem height (hx : x ∈ nodes t) : depth x ≤ depth t := by
  induction t with
  | wireIn => contradiction
  | nandNode a b ha hb =>
    simp only [nodes,List.mem_cons,List.mem_append] at hx
    rw [depth]
    rcases hx with rfl|h|h
    · rw [depth]
    · exact (ha h).trans (Nat.le_succ_of_le (le_max_left _ _))
    exact (hb h).trans (Nat.le_succ_of_le (le_max_right _ _))

def priority (t x : Term n) := depth x + if early t x then 0 else depth t + 1

theorem earlier (hy : y ∈ nodes t) (h : below x y) :
    priority t x < priority t y := by
  have hp := descent x y (internal t y hy) h
  have hq := fun he => prior t y x hy he h
  unfold priority
  by_cases he : early t y
  · rw [ite_eq_left he,ite_eq_left (hq he)];omega
  rw [ite_eq_right he]
  split <;> omega

theorem initial (hx : x ∈ nodes t) (he : early t x)
    (h : priority t y ≤ priority t x) : early t y := by
  have hl := height t x hx
  rw [priority,priority,ite_eq_left he] at h
  by_contra hn
  rw [ite_eq_right hn] at h
  omega

def schedule := ((pool t).toList).mergeSort fun x y => decide (priority t y ≤ priority t x)

theorem reorder : (schedule t).Perm (pool t).toList := List.mergeSort_perm _ _

theorem listed : x ∈ schedule t ↔ x ∈ nodes t := by
  rw [(reorder t).mem_iff,Finset.mem_toList,pool,List.mem_toFinset]

theorem distinct : (schedule t).Nodup :=
  (reorder t).nodup_iff.mpr (Finset.nodup_toList _)

theorem length : (schedule t).length = (pool t).card :=
  (reorder t).length_eq.trans (Finset.length_toList _)

theorem sorted : (schedule t).Pairwise (fun p q => priority t q ≤ priority t p) := by
  have h := List.pairwise_mergeSort
    (le := fun p q => decide (priority t q ≤ priority t p))
    (by
      intro p q r h₁ h₂
      exact decide_eq_true ((of_decide_eq_true h₂).trans (of_decide_eq_true h₁)))
    (by intro p q;simpa using le_total (priority t q) (priority t p))
    (pool t).toList
  simpa only [schedule,decide_eq_true_eq] using h
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
