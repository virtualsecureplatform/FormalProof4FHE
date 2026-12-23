module
public import FormalProof4FHE.TFHE.PBSCascadeJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Opening
open Double Triple.Dormant Fiber Cascade
open Chronology (graph)
variable {n a b e j k d l m : ℕ} {v u : ℚ}
variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun os => Measure.real P (Set.ofPred (Tilt.failure bits t d os))

open Cone (Slice compress rename includeGate)
def invariant (a : ℕ) (r : Slice) :=
  route a r.code ∧ (r.index 0 = 0 ∨ r.code.length < a)

theorem next (r : Slice) (p : Op) (h : invariant a r) (hp : readsLast p) :
    invariant a (includeGate r p) := by
  have hz (he : r.index 0 = 0) : readsLast (rename r p) := by
    rcases hp with hl|hr
    · exact Or.inl ((congrArg r.index hl).trans he)
    exact Or.inr ((congrArg r.index hr).trans he)
  rw [includeGate]
  split
  next i hi =>
    refine ⟨h.1,Or.inr (h.2.resolve_left fun he => ?_)⟩
    rw [Bands.nohit _ _ (hz he)] at hi
    contradiction
  exact ⟨⟨h.1,h.2.symm.imp_right hz⟩,Or.inl rfl⟩

theorem cached (os : List Op) (hl : route a os) :
    invariant a (compress n os) := by
  induction os with
  | nil => exact ⟨trivial,Or.inl rfl⟩
  | cons o os ih =>
    rcases hl.2 with h|h
    · exact ⟨easy _ _ ((Chronology.size n (o::os)).trans h),Bands.spare n (o::os) h⟩
    exact next _ _ (ih hl.1) h

theorem profile (os : List Op) (hl : route a os) :
    Frontier.fits (graph n os).toFinset a b := by
  induction os with
  | nil => exact Frontier.small _ (Nat.zero_le _)
  | cons o os ih =>
    rcases hl.2 with h|h
    · exact Frontier.small _ h
    have he := Frontier.after os o h n
    rw [graph,List.toFinset_cons]
    exact Frontier.insert _ _ (fun y hy => he y (List.mem_toFinset.mp hy)) (ih hl.1)

theorem inherits {os y : List Op} (hl : route a os) (hn : (graph n os).Nodup)
    (hy : y <:+ os) : route a y ∧ (graph n y).Nodup := by
  obtain ⟨r,rfl⟩ := hy
  induction r with
  | nil => exact ⟨hl,hn⟩
  | cons _ _ ih => exact ih hl.1 (List.nodup_cons.mp hn).2
end Circuit.Opening
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
