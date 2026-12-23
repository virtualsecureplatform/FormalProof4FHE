module
public import FormalProof4FHE.TFHE.PBSRootedConsume
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Chronology (graph number edge clean)
open Cone (Slice rename includeGate demand slice)
variable (n : ℕ) (os : List Op)

theorem skip (r : Slice) (p : Op) (js : List ℕ) (hz : 0 ∉ js)
    (h : covers n r (demand p js)) :
    covers n ⟨r.code,Shared.Circuit.push 0 r.index⟩ js := by
  intro u hu hv
  rcases h u hu hv with ⟨i,hi,he⟩|hc
  · rw [demand,ite_eq_right hz] at hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hj,h₀⟩ := List.mem_filter.mp hj
    cases j with
    | zero => contradiction
    | succ j => exact .inl ⟨_,hj,he⟩
  exact .inr hc

theorem properties (js : List ℕ) :
    clean n (slice n os js) ∧ covers n (slice n os js) js ∧
    (slice n os js).code.length ≤ os.length := by
  induction os generalizing js with
  | nil =>
    refine ⟨⟨trivial,List.nodup_nil,fun j => Nat.mod_lt _ (by omega)⟩,?_,le_rfl⟩
    exact fun _ hu hv => False.elim (Nat.not_lt.mpr hu hv)
  | cons p ps ih =>
    obtain ⟨hc,hk,hl⟩ := ih (demand p js)
    rw [slice,List.length_cons]
    split
    next hz =>
      refine ⟨Chronology.add n _ p hc,keep n _ p js hz hk,?_⟩
      rw [includeGate]
      split
      · exact Nat.le_succ_of_le hl
      exact Nat.succ_le_succ hl
    next hz =>
      refine ⟨⟨hc.1,hc.2.1,?_⟩,skip n _ p js hz hk,Nat.le_succ_of_le hl⟩
      intro j
      cases j with
      | zero => exact lt_of_lt_of_le (Nat.zero_lt_succ n) (Nat.le_add_right _ _)
      | succ j => exact hc.2.2 j
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
