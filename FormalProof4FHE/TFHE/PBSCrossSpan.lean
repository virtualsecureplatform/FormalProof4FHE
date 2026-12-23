module
public import FormalProof4FHE.TFHE.PBSCrossMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

variable {α : Type} [DecidableEq α] (q : α → Cipher)

/-- A binary functional vanishing on the exact nullspace is generated
by the observed binary rows whenever those observations have unit pivots. -/
theorem span (xs : List α) (hn : xs.Nodup) (hi : History.independent (xs.map q))
    (f : Direction → ZMod 2) (hf : linearBit f)
    (hz : ∀ d, nullOn (xs.map q) d → f d = 0) :
    ∃ s ⊆ xs.toFinset, ∀ d, f d = ∑ a ∈ s, bitRow (q a) d := by
  induction xs generalizing f with
  | nil =>
    refine ⟨∅,Finset.empty_subset _,fun d => ?_⟩
    rw [Finset.sum_empty]
    exact hz d (by simp [nullOn])
  | cons x xs ih =>
    rw [List.map_cons,History.independent] at hi
    obtain ⟨⟨e,he,hu⟩,hi⟩ := hi
    change coeff (q x) e = 1 at hu
    have hh := List.nodup_cons.mp hn
    let g := fun d => f d - f e * bitRow (q x) d
    have hg : linearBit g := by
      intro d v u
      simp only [g,hf d v u,bit_adjust]
      ring
    have hv (d) (hd : nullOn (xs.map q) d) : g d = 0 := by
      have h := hz (History.adjust d e (-coeff (q x) d)) (by
        rw [List.map_cons,nullOn,List.forall_mem_cons]
        exact ⟨by rw [linear,hu,mul_one,add_neg_cancel],adjust_null hd he _⟩)
      rw [hf,map_neg,neg_mul,mul_comm] at h
      exact (show g d = f d + f e * -red (coeff (q x) d) by unfold g bitRow; ring).trans
        (by rw [mul_neg];exact h)
    obtain ⟨s,hs,hu⟩ := ih hh.2 hi g hg hv
    have hx : x ∉ s := fun hx => hh.1 (List.mem_toFinset.mp (hs hx))
    rw [List.toFinset_cons]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (f e) with h|h
    · exact ⟨s,hs.trans (Finset.subset_insert _ _),fun d => by simpa [g,h] using hu d⟩
    refine ⟨insert x s,Finset.insert_subset_insert x hs,fun d => ?_⟩
    rw [Finset.sum_insert hx,←hu]
    simp only [g,h,one_mul]
    ring

theorem dependent (xs : List α) (hn : xs.Nodup) (hi : ¬ History.independent (xs.map q)) :
    ∃ s ⊆ xs.toFinset, s.Nonempty ∧ ∀ d, ∑ a ∈ s, bitRow (q a) d = 0 := by
  induction xs with
  | nil => exact False.elim (hi trivial)
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,History.independent] at hi
    rw [List.toFinset_cons]
    by_cases he : History.independent (xs.map q)
    · obtain ⟨s,hs,hu⟩ := span q xs ht he (bitRow (q x)) (bit_adjust (q x))
        (vanished _ _ fun h => hi ⟨h,he⟩)
      have hm : x ∉ s := fun h => hx (List.mem_toFinset.mp (hs h))
      refine ⟨insert x s,Finset.insert_subset_insert x hs,Finset.insert_nonempty _ _,fun d => ?_⟩
      rw [Finset.sum_insert hm,←hu]
      exact (show ∀ a : ZMod 2, a+a = 0 by decide) _
    obtain ⟨s,hs,hu⟩ := ih ht he
    exact ⟨s,hs.trans (Finset.subset_insert _ _),hu⟩

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
