module
public import FormalProof4FHE.TFHE.PBSStarGraph
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ} (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word)
  (x : Cipher) (m : MasksIn n)

/-- Preserve the last edge when extracting the dependence. Thus
the selected set cannot consist of a loop on the fixed vertex. -/
theorem detect (es : List (Edge (n+1))) (p : Edge (n+1))
    (hn : (p::es).Nodup) (hp : p ≠ (0,0))
    (hi : History.independent (es.map (pair s bits e x m)))
    (hf : ¬ History.independent ((p::es).map (pair s bits e x m))) :
    bad (p::es) (prepend (extra x) m) := by
  let q := pair s bits e x m
  obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
  rw [List.map_cons,History.independent] at hf
  obtain ⟨u,hs,hu⟩ := Cross.span q es ht hi (bitRow (q p)) (bit_adjust (q p))
    (vanished _ _ fun h => hf ⟨h,hi⟩)
  have hm : p ∉ u := fun h => hx (List.mem_toFinset.mp (hs h))
  rw [bad,List.toFinset_cons]
  refine ⟨insert p u,Finset.insert_subset_insert p hs,⟨p,Finset.mem_insert_self _ _,hp⟩,fun r _ i => ?_⟩
  have hh : ∑ a ∈ insert p u, bitRow (q a) (lowSlot i r) = 0 := by
    rw [Finset.sum_insert hm,←hu]
    exact (show ∀ a : ZMod 2, a+a = 0 by decide) _
  simpa only [q,Star.actual,relation] using hh
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
