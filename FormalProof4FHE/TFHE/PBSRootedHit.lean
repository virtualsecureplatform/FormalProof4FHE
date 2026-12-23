module
public import FormalProof4FHE.TFHE.PBSFanInTable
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

theorem ordered_swap (a b : ℕ) : ordered (a,b) = ordered (b,a) := by
  rcases lt_trichotomy a b with h|h|h
  · simp [ordered,h,not_lt.mpr h.le]
  · rw [h]
  simp [ordered,h,not_lt.mpr h.le]

theorem hit (p : Op) (i : ℕ) (h : Cone.find os p = some i) :
    edge n os.length p ∈ graph n os := by
  induction os generalizing i p with
  | nil => contradiction
  | cons o ps ih =>
    obtain ⟨a,b⟩ := p
    cases a with
    | zero => contradiction
    | succ a =>
      cases b with
      | zero => contradiction
      | succ b =>
        change edge n ps.length (a,b) ∈ edge n ps.length o :: graph n ps
        rw [Cone.find] at h
        split at h
        next he =>
          refine List.mem_cons.mpr (Or.inl ?_)
          rcases he with rfl|rfl
          · rfl
          exact ordered_swap _ _
        next =>
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
          exact List.mem_cons_of_mem _ (ih (a,b) j hj)

/-- A slice leaves only requested outputs without consumers. -/
def address (r : Slice) (j : ℕ) := number n r.code.length (r.index j)

def consumed (os : List Op) (u : ℕ) := ∃ q ∈ graph n os, q.1 = u ∨ q.2 = u

def covers (r : Slice) (js : List ℕ) :=
  ∀ u, n+1 ≤ u → u < n+1+r.code.length →
    (∃ j ∈ js, address n r j = u) ∨ consumed n r.code u

theorem edge_present (r : Slice) (p : Op) :
    ordered (address n r p.1,address n r p.2) ∈ graph n (includeGate r p).code := by
  rw [includeGate]
  split
  next i hi => exact hit n _ _ i hi
  exact List.mem_cons_self

theorem inputs (r : Slice) (p : Op) :
    consumed n (includeGate r p).code (address n r p.1) ∧
    consumed n (includeGate r p).code (address n r p.2) := by
  have he := edge_present n r p
  rw [ordered] at he
  split at he
  · exact ⟨⟨_,he,Or.inr rfl⟩,⟨_,he,Or.inl rfl⟩⟩
  exact ⟨⟨_,he,Or.inl rfl⟩,⟨_,he,Or.inr rfl⟩⟩
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
