module
public import FormalProof4FHE.TFHE.PBSExposureEdges
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
variable (s : Finset Op) (a b : ℕ)

def applied (f : ℕ → Space) (x : Space) := edgesum s (replaceAt a f x)

def rest (f : ℕ → Space) (x x' : Space) :=
  applied (s.erase (a,b)) a f x - applied (s.erase (a,b)) a f x'

theorem split_at (hb : witnessAt s a b) (f : ℕ → Space) (x : Space) :
    applied s a f x = label x (f b) + applied (s.erase (a,b)) a f x := by
  unfold applied edgesum
  rw [← Finset.add_sum_erase _ _ hb.1.1]
  simp only [replaceAt,↓reduceIte,ne_of_lt hb.1.2]

theorem stable (hs : orderedEdges s) (hl : lastAt s a)
    (f g : ℕ → Space) (h : ∀ j < a, f j = g j) (x : Space) :
    applied s a f x = applied s a g x := by
  apply congruent _ (a+1) hs (fun e he => Nat.lt_succ_of_le (hl e he))
  intro j hj
  by_cases h₁ : j = a
  · simp [replaceAt,h₁]
  simp [replaceAt,h₁,h j (by omega)]

theorem stable_rest (hs : orderedEdges s) (hl : lastAt s a) (hb : witnessAt s a b)
    (f g : ℕ → Space) (h : ∀ j < b, f j = g j) (x x' : Space) :
    rest s a b f x x' = rest s a b g x x' := by
  unfold rest applied edgesum
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨u,w⟩ he
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp he
  have h₁ : w ≤ u := hs _ hm
  have h₂ : u ≤ a := hl _ hm
  by_cases hu : u = a
  · subst u
    by_cases hw : w = a
    · simp [replaceAt,hw]
    have h₃ := hb.2 w ⟨hm,lt_of_le_of_ne h₁ hw⟩
    have h₄ : w ≠ b := fun he => hn (by rw [he])
    simp [replaceAt,hw,h w (lt_of_le_of_ne h₃ h₄)]
  have hw : w ≠ a := by omega
  simp [replaceAt,hu,hw]
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
