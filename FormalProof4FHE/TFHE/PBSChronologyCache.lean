module
public import FormalProof4FHE.TFHE.PBSChronologyUnique
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Cone (Slice includeGate rename compress)

def clean (n : ℕ) (r : Slice) :=
  bounded n r.code ∧ (graph n r.code).Nodup ∧ ∀ j, r.index j < n+1+r.code.length

theorem add (n : ℕ) (r : Slice) (p : Op) (h : clean n r) : clean n (includeGate r p) := by
  obtain ⟨hb,hn,hi⟩ := h
  rw [includeGate]
  split
  next i he =>
    refine ⟨hb,hn,?_⟩
    intro j
    cases j with
    | zero =>
      change i < n+1+r.code.length
      exact (Radius.lookup_lt _ _ i he).trans_le (Nat.le_add_left _ _)
    | succ j => exact hi j
  next he =>
    have hp : fits n r.code.length (rename r p) := ⟨hi _,hi _⟩
    refine ⟨⟨hp,hb⟩,List.nodup_cons.mpr ⟨fresh _ _ _ hb hp he,hn⟩,?_⟩
    intro j
    cases j with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (hi j)

theorem cache (n : ℕ) (os : List Op) : clean n (compress n os) := by
  induction os with
  | nil => exact ⟨trivial,List.nodup_nil,fun j => Nat.mod_lt _ (by omega)⟩
  | cons o os ih => exact Chronology.add n _ o ih

theorem distinct (n : ℕ) (os : List Op) : (graph n (Cone.distinct n os)).Nodup :=
  (cache n os).2.1

theorem size (n : ℕ) (os : List Op) : (Cone.distinct n os).length ≤ os.length := by
  rw [Cone.distinct]
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [compress,includeGate]
    split
    · exact Nat.le_succ_of_le ih
    exact Nat.succ_le_succ ih
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
