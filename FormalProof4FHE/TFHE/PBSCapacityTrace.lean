module
public import FormalProof4FHE.TFHE.PBSCapacityCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

variable (s : Setup stock) (t : Twiddles) (f : ℕ → Cipher) (w : Sample)

theorem in_root (os : List Op) (h : linked os) (x : Cipher) (hx : x ∈ prior s t f w os) :
    x ∈ subtree s t f w os 0 := by
  induction os with
  | nil => exact (List.not_mem_nil hx).elim
  | cons o os ih =>
    rw [prior,List.mem_cons] at hx
    rw [subtree,tree,Shared.Circuit.push,past,query_eq,List.mem_cons,List.mem_append]
    apply hx.imp_right
    intro hc
    rcases h.1 with he|hl|hr
    · subst os
      exact (List.not_mem_nil hc).elim
    · rw [hl]; exact .inl (ih h.2 hc)
    rw [hr]
    exact .inr (ih h.2 hc)

theorem current_iff (os : List Op) (o : Op) (h : linked (o::os)) :
    Stride.Shiftable (record (withRing s w.1) t w.2.2 (tree f os o.1) (tree f os o.2) w.2.1)
      ↔ Signed.mobile s t f os o w := by
  refine ⟨?_,Signed.current s t w f _ _⟩
  rw [record,query_eq]
  rintro ⟨e,hh,he⟩
  refine ⟨e,fun x hx => hh x (List.mem_append.mpr ?_),he⟩
  change x ∈ prior s t f w os at hx
  rcases h.1 with hn|hl|hr
  · subst os
    exact (List.not_mem_nil hx).elim
  · rw [hl]; exact .inl (in_root s t f w os h.2 x hx)
  rw [hr]
  exact .inr (in_root s t f w os h.2 x hx)

theorem ordered_query (os : List Op) (o : Op) :
    request s t f w os (ordered o) = request s t f w os o := by
  rw [ordered]
  split
  · exact swap_query _ _
  rfl

theorem linked_ordered (os : List Op) (o : Op) (h : linked (o::os)) :
    linked (ordered o::os) := by
  rw [ordered]
  split
  · exact ⟨h.1.imp_right Or.symm,h.2⟩
  exact h

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
