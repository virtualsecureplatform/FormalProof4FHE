module
public import FormalProof4FHE.TFHE.PBSChronologyDetect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)
variable (os : List Op) (o : Op)

def event (R : RingTape) (z : Masks n) :=
  Slide.loss bits t os o (k,(z.1,e),R,z.2,r)

theorem relation (hn : (graph n (o::os)).Nodup) (R : RingTape) (z : Masks n)
    (h : event bits k t e r os o R z) :
    ∃ T ⊆ (graph n os).toFinset, edgesum (insert (edge n os.length o) T)
      ((trace bits k t e r os).get R z) = 0 := by
  let f := Circuit.inputs bits k (z.1,e)
  let s := secret k
  let w : Sample := (R,z.2,r)
  have hu (j : ℕ) : f (j % (n+1)) = f j := by
    simp only [f,Circuit.inputs,Shared.Circuit.source,Cone.reduce_mod]
  have hi : History.independent (prior s t f w os) := not_not.mp h.1
  have hl : ¬Free ⟨prior s t f w os,request s t f w os o⟩ := by
    intro hh
    apply h.2
    rw [prior,History.independent]
    exact ⟨hh,hi⟩
  rw [history s t f w hu os] at hi hl
  rw [←asked s t f w hu os o] at hl
  exact detect (wire s t f w (n+1) os) _ _ hn hi hl

theorem mean (hn : (graph n (o::os)).Nodup) :
    (𝔼 R, 𝔼 z, flag (event bits k t e r os o R z)) ≤ 2^os.length/2^637 := by
  let es := insert (edge n os.length o) (graph n os).toFinset
  have hs (p : Op) (h : p ∈ es) : p.2 ≤ p.1 ∧ p.1 < n+1+os.length := by
    have hp : p ∈ graph n (o::os) := by
      rw [←List.mem_toFinset,graph,List.toFinset_cons]
      exact h
    obtain ⟨he,hl⟩ := graph_ok n (o::os) p hp
    rw [List.length_cons] at hl
    exact ⟨he,Nat.lt_of_succ_lt_succ hl⟩
  have hv (p : Op) (h : p ∈ es) : Available (trace bits k t e r os) p.1 ∧
      Available (trace bits k t e r os) p.2 :=
    ⟨available _ _ _ _ _ _ _ (hs p h).2,available _ _ _ _ _ _ _ ((hs p h).1.trans_lt (hs p h).2)⟩
  refine (Exposure.union_bound (trace bits k t e r os) (graph n os).toFinset
    (edge n os.length o) _ (fun p h => (hs p h).1) hv ?_ (relation bits k t e r os o hn)).trans ?_
  · intro R z h p _
    exact full _ _ _ _ _ os (not_not.mp h.1) _
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mp (show
    (edge n os.length o :: graph n os).Nodup from hn)).2,graph_length]
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
