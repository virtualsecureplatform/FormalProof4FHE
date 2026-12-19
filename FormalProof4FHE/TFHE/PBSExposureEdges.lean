module
public import FormalProof4FHE.TFHE.PBSExposurePair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
/-- Each undirected edge is stored with its later vertex first.
Loops are retained. The vertices may be plaintext inputs or outputs. -/
def orderedEdges (s : Finset Op) := ∀ e ∈ s, e.2 ≤ e.1
def lastAt (s : Finset Op) (a : ℕ) := ∀ e ∈ s, e.1 ≤ a

def adjacent (s : Finset Op) (a b : ℕ) := (a,b) ∈ s ∧ b < a
def witnessAt (s : Finset Op) (a b : ℕ) :=
  adjacent s a b ∧ ∀ j, adjacent s a j → j ≤ b

theorem cases_at (s : Finset Op) (a : ℕ) (hs : orderedEdges s) (hl : lastAt s a)
    (ha : ∃ e ∈ s, e.1 = a) :
    ((a,a) ∈ s ∧ ∀ e ∈ s.erase (a,a), e.1 < a) ∨
    ∃ b, witnessAt s a b := by
  classical
  let t := (s.image Prod.snd).filter fun j => adjacent s a j
  have ht (j : ℕ) : j ∈ t ↔ adjacent s a j := by
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun h => Finset.mem_image.mpr ⟨(a,j),h.1,rfl⟩
  by_cases h : t.Nonempty
  · exact Or.inr ⟨t.max' h,(ht _).mp (t.max'_mem h),fun j hj => t.le_max' j ((ht _).mpr hj)⟩
  have he (e) (h₁ : e ∈ s) (h₂ : e.1 = a) : e = (a,a) := by
    have h₃ := hs e h₁
    apply Prod.ext h₂
    apply le_antisymm (h₃.trans_eq h₂)
    by_contra! h₄
    have hh : (a,e.2) ∈ s := by rwa [←h₂]
    exact h ⟨e.2,(ht _).mpr ⟨hh,h₄⟩⟩
  obtain ⟨e,h₁,h₂⟩ := ha
  have hk (p) (hp : p ∈ s.erase (a,a)) : p.1 < a := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
    exact lt_of_le_of_ne (hl p hm) fun hh => hne (he p hm hh)
  exact Or.inl ⟨he e h₁ h₂ ▸ h₁,hk⟩

def edgesum (s : Finset Op) (f : ℕ → Space) : Marks :=
  ∑ e ∈ s, label (f e.1) (f e.2)

def replaceAt (a : ℕ) (f : ℕ → Space) (x : Space) (i : ℕ) := if i = a then x else f i

theorem replace_eq (a : ℕ) (f : ℕ → Space) :
    replaceAt a f (f a) = f := by
  funext i
  simp only [replaceAt]
  split <;> simp_all

theorem congruent (s : Finset Op) (a : ℕ) (hs : orderedEdges s)
    (hl : ∀ e ∈ s, e.1 < a) (f g : ℕ → Space) (he : ∀ j < a, f j = g j) :
    edgesum s f = edgesum s g := by
  apply Finset.sum_congr rfl
  intro e hh
  rw [he _ (hl e hh),he _ ((hs e hh).trans_lt (hl e hh))]
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
