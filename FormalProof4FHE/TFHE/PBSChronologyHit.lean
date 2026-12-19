module
public import FormalProof4FHE.TFHE.PBSChronologyPermute
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def equivalent (n d : ℕ) (os : List Op) (o : Op) (k : ℕ) :=
  ∃ ps p, (graph n (p::ps)).Nodup ∧ (p::ps).length ≤ k ∧
    ∀ (b : Fin (n+1) → Bool) (t : Twiddles) (v : Batch (n+1)),
      Coupled.fault d b t os o v → Coupled.fault d b t ps p v

/-- If the output is read from the cache, use the first occurrence.
The selected instruction is fixed before any masks or errors are drawn. -/
theorem hit (n d : ℕ) (os : List Op) (o : Op) (i : ℕ)
    (hn : (graph n os).Nodup) (hh : Cone.find os o = some i) : equivalent n d os o os.length := by
  induction os generalizing o i with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := o
    cases a with
    | zero => contradiction
    | succ a =>
      cases b with
      | zero => contradiction
      | succ b =>
        rw [Cone.find] at hh
        split at hh
        next he =>
          refine ⟨ps,p,hn,le_rfl,?_⟩
          intro bits t v h
          have he' : Coupled.fault d bits t ps (a,b) v := h
          rcases he with rfl|rfl
          · exact he'
          exact Chronology.swap (d := d) bits t ps (a,b) v he'
        rw [graph] at hn
        obtain ⟨j,hj,_⟩ := Option.map_eq_some_iff.mp hh
        obtain ⟨qs,q,hq,hl,he⟩ := ih (a,b) j (List.nodup_cons.mp hn).2 hj
        exact ⟨qs,q,hq,Nat.le_succ_of_le hl,fun bits t v h => he bits t v h⟩

theorem reduce (n d : ℕ) (os : List Op) (o : Op) :
    equivalent n d os o (Cone.distinct n (o::os)).length := by
  have ha := distinct n (o::os)
  rw [Cone.distinct,Cone.compress,Cone.includeGate] at ha ⊢
  split at ha
  next i h =>
    obtain ⟨ps,p,hp,hl,he⟩ := hit n d (Cone.distinct n os) _ _ ha h
    exact ⟨ps,p,hp,hl,fun b t v h => he b t v (renamed b t os o v h)⟩
  next =>
    exact ⟨Cone.distinct n os,Cone.rename (Cone.compress n os) o,ha,le_rfl,fun b t v h => renamed b t os o v h⟩
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
