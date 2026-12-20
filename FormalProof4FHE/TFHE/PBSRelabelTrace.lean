module
public import FormalProof4FHE.TFHE.PBSRelabelIndex
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Relabel
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
variable (s : Finset Op)

variable {ρ : Type} (v : Exposure.Trace ρ)

def trace : Exposure.Trace ρ where
  get R z j := v.get R z (index σ.symm j)
  ok := v.ok
  earlier := v.earlier

theorem read (R : RingTape) (z : ρ) (p : Op) :
    label ((trace σ v).get R z (edge σ p).1) ((trace σ v).get R z (edge σ p).2) =
    label (v.get R z p.1) (v.get R z p.2) := by
  rw [trace,edge,ordered]
  split
  · simp only [Prod.fst_swap,Prod.snd_swap,inverse]
    exact label_comm _ _
  simp only [inverse]

theorem summed (hs : orderedEdges s) (R : RingTape) (z : ρ) :
    edgesum (image σ s) ((trace σ v).get R z) = edgesum s (v.get R z) := by
  rw [edgesum,edgesum,image,Finset.sum_image (inj σ s hs)]
  exact Finset.sum_congr rfl fun p _ => read σ v R z p

theorem witnessed (hs : orderedEdges s) (R : RingTape) (z : ρ)
    (hp : ∀ j < n+1, v.ok R z j) (h : Padded.witnessed v R s z) :
    Padded.witnessed (trace σ v) R (image σ s) z := by
  obtain ⟨u,hu,hn,hok,he⟩ := h
  refine ⟨image σ u,Finset.image_subset_image hu,hn.image _,?_,
    (summed σ u v (fun p h => hs p (hu h)) R z).trans he⟩
  intro p h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  by_cases h₁ : q.1 < n+1
  · exact hp _ (limit σ q (hs q (hu hq)) h₁)
  rw [fixed σ q (hs q (hu hq)) (not_lt.mp h₁)]
  exact hok _ hq

variable [Fintype ρ]
theorem supplied {a : ℕ} (ha : n+1 ≤ a) (h : Leaf.supplied v a) :
    Leaf.supplied (trace σ v) a := by
  obtain ⟨α,hf,hn,F,h₁,h₂⟩ := h
  refine ⟨α,hf,hn,F,⟨h₁.1,?_⟩,h₂⟩
  intro R P hp
  simp only [trace,later σ.symm ha]
  exact h₁.2 R P fun z z' x he => hp z z' x fun j hj => he _ (before σ.symm ha hj)
end Circuit.Relabel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
