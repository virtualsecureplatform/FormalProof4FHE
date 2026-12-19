module
public import FormalProof4FHE.TFHE.PBSStarUnary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ} (s : Finset (Edge (n+1)))

def touches := ∃ e ∈ s, e ≠ (0,0)

theorem witness (hs : sorted s) (h : touches s) :
    ∃ a b : Fin (n+1), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ (r : Fin 7) (v : Column (n+1)), ∃ z, relation s r (v + corners a b r z) ≠ 0 := by
  by_cases hd : ∀ e ∈ s, e.1 = 0 ∨ e.1 = e.2
  · by_cases hu : ∀ e ∈ s, e.1 = e.2
    · obtain ⟨⟨a,b⟩,ha,hh⟩ := h
      have he : a = b := hu _ ha
      subst b
      have hn : a ≠ 0 := fun hk => hh (Prod.ext hk hk)
      refine ⟨a,a,hn,hn,fun r v => ?_⟩
      by_contra! hz
      have hh := two_sum s hu v a r ha
      have h₀ : relation s r v = 0 := by simpa [corners] using hz 0
      have h₁ : relation s r (v + deltaAt a r) = 0 := hz 1
      rw [h₀,h₁,zero_add] at hh
      exact zero_ne_one hh
    push Not at hu
    obtain ⟨⟨x,a⟩,he,hx⟩ := hu
    have h₀ : x = 0 := (hd _ he).resolve_right hx
    subst x
    have hn : a ≠ 0 := Ne.symm hx
    refine ⟨a,a,hn,hn,fun r v => ?_⟩
    by_contra! hz
    have hh := unary s a hn he hd r v
    have h₀ : relation s r v = 0 := by simpa [corners] using hz 0
    have h₃ : relation s r (v + deltaAt a r + deltaAt a r) = 0 := by
      rw [add_assoc]
      exact hz 3
    rw [h₀,h₃,zero_add] at hh
    exact zero_ne_one hh
  push Not at hd
  obtain ⟨⟨a,b⟩,ha,hz,hn⟩ := hd
  have hab : a < b := lt_of_le_of_ne (hs _ ha) hn
  refine ⟨a,b,hz,fun he => (Fin.not_lt_zero a) (he ▸ hab),fun r v => ?_⟩
  by_contra! hu
  have hh := four_sum s hs v a b r hab ha
  have h₀ : relation s r v = 0 := by simpa [corners] using hu 0
  have h₁ : relation s r (v + deltaAt a r) = 0 := hu 1
  have h₂ : relation s r (v + deltaAt b r) = 0 := hu 2
  have h₃ : relation s r (v + deltaAt a r + deltaAt b r) = 0 := by
    rw [add_assoc]
    exact hu 3
  rw [h₀,h₁,h₂,h₃,zero_add,zero_add,zero_add] at hh
  exact zero_ne_one hh

end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
