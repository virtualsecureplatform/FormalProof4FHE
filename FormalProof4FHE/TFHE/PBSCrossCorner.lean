module
public import FormalProof4FHE.TFHE.PBSCrossEdge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

variable {n : ℕ} (s : Finset (Edge n))

def sorted := ∀ e ∈ s, e.1 ≤ e.2

theorem four_sum (hs : sorted s) (v : Column n) (a b : Fin n) (r : Fin 7)
    (hab : a < b) (h : (a,b) ∈ s) :
    relation s r v + relation s r (v + deltaAt a r) +
      relation s r (v + deltaAt b r) + relation s r (v + deltaAt a r + deltaAt b r) = 1 := by
  unfold relation
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (a,b) h]
  · exact mixed v a b r hab
  exact fun e he hn => unordered v a b r e (hs _ he) hab hn

theorem two_sum (hs : ∀ e ∈ s, e.1 = e.2) (v : Column n) (a : Fin n) (r : Fin 7)
    (h : (a,a) ∈ s) : relation s r v + relation s r (v + deltaAt a r) = 1 := by
  unfold relation
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem (a,a) h]
  · simp only [sampleBit,move,↓reduceIte]
    rw [show valAt v (a,a) - stride r - stride r = valAt v (a,a) - 2*stride r by ring,flip]
  intro e he hn
  have ha : e.1 ≠ a := fun h => hn (Prod.ext h ((hs e he).symm.trans h))
  rw [absent v e a r ha (fun h => ha ((hs e he).trans h))]
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) _

def corners (a b : Fin n) (r : Fin 7) : Fin 4 → Column n :=
  ![0,deltaAt a r,deltaAt b r,deltaAt a r + deltaAt b r]

theorem old (a b : Fin n) (r j : Fin 7) (hj : j < r) (v : Column n) (z : Fin 4) :
    relation s j (v + corners a b r z) = relation s j v := by
  fin_cases z <;> simp [corners,← add_assoc,unchanged j r hj]

theorem witness (hs : sorted s) (h : s.Nonempty) :
    ∃ a b, ∀ (r : Fin 7) (v : Column n), ∃ z, relation s r (v + corners a b r z) ≠ 0 := by
  by_cases hd : ∀ e ∈ s, e.1 = e.2
  · obtain ⟨⟨a,b⟩,ha⟩ := h
    have he : a = b := hd _ ha
    subst b
    refine ⟨a,a,fun r v => ?_⟩
    by_contra! hu
    have hh := two_sum s hd v a r ha
    have h₀ : relation s r v = 0 := by simpa [corners] using hu 0
    have h₁ : relation s r (v + deltaAt a r) = 0 := hu 1
    rw [h₀,h₁,zero_add] at hh
    exact zero_ne_one hh
  push Not at hd
  obtain ⟨⟨a,b⟩,ha,hn⟩ := hd
  refine ⟨a,b,fun r v => ?_⟩
  by_contra! hu
  have hh := four_sum s hs v a b r (lt_of_le_of_ne (hs _ ha) hn) ha
  have h₀ : relation s r v = 0 := by simpa [corners] using hu 0
  have h₁ : relation s r (v + deltaAt a r) = 0 := hu 1
  have h₂ : relation s r (v + deltaAt b r) = 0 := hu 2
  have h₃ : relation s r (v + deltaAt a r + deltaAt b r) = 0 := by
    rw [add_assoc]
    exact hu 3
  rw [h₀,h₁,h₂,h₃,zero_add,zero_add,zero_add] at hh
  exact zero_ne_one hh

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
