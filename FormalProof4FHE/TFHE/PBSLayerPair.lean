module
public import FormalProof4FHE.TFHE.PBSLayerShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ}

def same (p q : Duo n) := p = q ∨ p = q.swap

def occurs (p : Duo n) (i : Fin n) := p.1 = i ∨ p.2 = i
def extra (p q : Duo n) := ∃ i, occurs p i ∧ ¬ occurs q i

theorem different (p q : Duo n) (h : ¬ same p q) : extra p q ∨ extra q p := by
  by_contra hn
  have hp (i) (hi : occurs p i) : occurs q i := not_not.mp fun he => hn (.inl ⟨i,hi,he⟩)
  have hq (i) (hi : occurs q i) : occurs p i := not_not.mp fun he => hn (.inr ⟨i,hi,he⟩)
  apply h
  have h₁ := hp _ (.inl rfl)
  have h₂ := hp _ (.inr rfl)
  have h₃ := hq _ (.inl rfl)
  have h₄ := hq _ (.inr rfl)
  unfold occurs at *
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · left
    exact Prod.ext h₁.symm (by rcases h₄ with h|h <;> grind)
  · left;exact Prod.ext h₁.symm h₂.symm
  · right;exact Prod.ext h₁.symm h₂.symm
  left
  exact Prod.ext (by rcases h₃ with h|h <;> grind) h₂.symm

theorem add_moves {f g : MasksIn n → Suffix → ZMod 2} {a : Fin n} {d : ℕ}
    (hf : Moves f a d 1) (hg : Moves g a d 0) : mobile (fun m => f m + g m) := by
  refine ⟨a,d,fun m u j => ?_⟩
  simp only [Pi.add_apply,hf m u j,hg m u j,zero_mul,add_zero]
  ac_rfl

variable (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word)

theorem moves_occurs (p : Duo n) (i : Fin n) (h : occurs p i) :
    ∃ d, Moves (base s bits e p) i d 1 := by
  by_cases h₁ : p.1 = i
  · by_cases h₂ : p.2 = i
    · exact ⟨131072,by simpa using moves_base s bits e p i 131072 1 (by norm_num [h₁,h₂])⟩
    exact ⟨262144,by simpa using moves_base s bits e p i 262144 1 (by norm_num [h₁,h₂])⟩
  exact ⟨262144,by simpa using moves_base s bits e p i 262144 1 (by norm_num [h₁,h.resolve_left h₁])⟩

theorem mobile_base (p : Duo n) : mobile (base s bits e p) :=
  ⟨p.1,moves_occurs s bits e p p.1 (.inl rfl)⟩

theorem mobile_extra (p q : Duo n) (h : extra p q) :
    mobile (fun m => base s bits e p m + base s bits e q m) := by
  obtain ⟨i,hp,hq⟩ := h
  obtain ⟨d,hd⟩ := moves_occurs s bits e p i hp
  obtain ⟨h₁,h₂⟩ := not_or.mp hq
  apply add_moves hd
  simpa using moves_base s bits e q i d 0 (by simp [h₁,h₂])

theorem mobile_pair (p q : Duo n) (h : ¬ same p q) :
    mobile (fun m => base s bits e p m + base s bits e q m) := by
  rcases different p q h with he|he
  · exact mobile_extra _ _ _ _ _ he
  simpa only [add_comm] using mobile_extra s bits e q p he

theorem mobile_mixed (a : Fin n) (x : Cipher) :
    mobile (fun m => probe (mixed s bits e a x m)) :=
  ⟨a,262144,by simpa using moves_mixed s bits e a a x 262144 1 (by simp)⟩

theorem mixed_base (a : Fin n) (x : Cipher) (p : Duo n) :
    mobile (fun m => base s bits e p m + probe (mixed s bits e a x m)) := by
  by_cases h : ∃ i, occurs p i ∧ i ≠ a
  · obtain ⟨i,hi,hne⟩ := h
    obtain ⟨d,hd⟩ := moves_occurs s bits e p i hi
    apply add_moves hd
    simpa using moves_mixed s bits e i a x d 0 (by simp [Ne.symm hne])
  have h₁ : p.1 = a := not_not.mp fun he => h ⟨_,.inl rfl,he⟩
  have h₂ : p.2 = a := not_not.mp fun he => h ⟨_,.inr rfl,he⟩
  have hf : Moves (base s bits e p) a 262144 0 := by
    have hx := moves_base s bits e p a 262144 2 (by norm_num [h₁,h₂])
    rw [show ((2:ℤ):ZMod 2) = 0 by decide] at hx
    exact hx
  have hg : Moves (fun m => probe (mixed s bits e a x m)) a 262144 1 := by
    simpa using moves_mixed s bits e a a x 262144 1 (by simp)
  simpa only [add_comm] using add_moves hg hf

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
