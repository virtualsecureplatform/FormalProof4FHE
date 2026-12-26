module
public import FormalProof4FHE.TFHE.PBSRootedHit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph number edge clean)
open Cone (Slice rename includeGate demand slice)
variable (n : ℕ) (os : List Op)

variable (r : Slice) (p : Op)

theorem previous (j : ℕ) :
    address n (includeGate r p) (j+1) = address n r j := by
  rw [includeGate]
  split <;> rfl

theorem persists (u : ℕ) (h : consumed n r.code u) :
    consumed n (includeGate r p).code u := by
  rw [includeGate]
  split
  · exact h
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,List.mem_cons_of_mem _ hq,he⟩

theorem requested (u : ℕ) (h : n+1+r.code.length ≤ u)
    (hu : u < n+1+(includeGate r p).code.length) :
    address n (includeGate r p) 0 = u := by
  rw [includeGate] at hu ⊢
  split at hu
  · exact False.elim (Nat.not_lt.mpr h hu)
  next =>
    change u < n+1+(r.code.length+1) at hu
    change n+1+r.code.length = u
    omega

theorem keep (js : List ℕ) (hz : 0 ∈ js) (h : covers n r (demand p js)) :
    covers n (includeGate r p) js := by
  intro u hu hv
  by_cases hx : n+1+r.code.length ≤ u
  · exact .inl ⟨0,hz,requested n r p u hx hv⟩
  rcases h u hu (Nat.lt_of_not_le hx) with ⟨i,hi,he⟩|hc
  · rw [demand,ite_eq_left hz,List.mem_cons,List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact .inr (he ▸ (inputs n r p).1)
    · exact .inr (he ▸ (inputs n r p).2)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hj,h₀⟩ := List.mem_filter.mp hj
    cases j with
    | zero => contradiction
    | succ j => exact .inl ⟨_,hj,(previous n r p j).trans he⟩
  exact .inr (persists n r p u hc)
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
