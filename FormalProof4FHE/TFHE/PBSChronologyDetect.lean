module
public import FormalProof4FHE.TFHE.PBSChronologyRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
theorem active (f : ℕ → Cipher) (p : Op) (i : Suffix) (r : Fin 7) (b : Bool) :
    bitRow (read f p) (singleRow (rearAt i) r (slotAt b) 1) =
      label (Smooth.suffix (f p.1)) (Smooth.suffix (f p.2)) i r b := by
  refine (slot_response _ _ _ _).trans ?_
  exact congrFun (congrFun (tag_congr (Layer.entry_nand (f p.1) (f p.2) (rearAt i))) r) b

theorem binary (f : ℕ → Cipher) (s : Finset Op)
    (h : ∀ d, ∑ p ∈ s, bitRow (read f p) d = 0) :
    edgesum s (fun j => Smooth.suffix (f j)) = 0 := by
  funext i r b
  have he := h (singleRow (rearAt i) r (slotAt b) 1)
  simp only [edgesum,Finset.sum_apply,Pi.zero_apply]
  simpa only [active] using he

theorem detect (f : ℕ → Cipher) (ps : List Op) (p : Op) (hn : (p::ps).Nodup)
    (hi : History.independent (ps.map (read f)))
    (hl : ¬Free ⟨ps.map (read f),read f p⟩) :
    ∃ T ⊆ ps.toFinset, edgesum (insert p T) (fun j => Smooth.suffix (f j)) = 0 := by
  obtain ⟨hp,hs⟩ := List.nodup_cons.mp hn
  obtain ⟨T,ht,he⟩ := Cross.span (read f) ps hs hi (bitRow (read f p)) (bit_adjust _)
    (vanished _ _ hl)
  have h₀ : p ∉ T := fun h => hp (List.mem_toFinset.mp (ht h))
  refine ⟨T,ht,binary _ _ fun d => ?_⟩
  rw [Finset.sum_insert h₀,← he]
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) _
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
