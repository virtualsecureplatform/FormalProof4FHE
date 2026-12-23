module
public import FormalProof4FHE.TFHE.PBSFoldedCapacity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
open Signed (marks Fingerprint)

theorem targets (m : ℕ) (cs : List Cipher) :
    ∃ T : Entries m → Fingerprint,
      cs.length ≤ m → ∀ x, ¬ Stride.Shiftable ⟨cs,x⟩ → ∃ i, marks x = T i := by
  classical
  by_cases hn : cs.length ≤ m
  · obtain ⟨U,hU,h⟩ := Pivot.coordinates cs
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (count U m (hU.trans hn))
    let P := fun i x => ¬ Stride.Shiftable ⟨cs,x⟩ ∧ e (Pivot.encode U x) = i
    let rep := fun i => if h : ∃ x, P i x then h.choose else (0 : Cipher)
    have hr (i) (hp : ∃ x, P i x) : P i (rep i) := by
      rw [show rep i = hp.choose by simp [rep,hp]]
      exact hp.choose_spec
    refine ⟨fun i => marks (rep i),fun _ x hx => ?_⟩
    obtain ⟨hy,he⟩ := hr (e (Pivot.encode U x)) ⟨x,hx,rfl⟩
    exact ⟨_,h x _ hx hy (Pivot.agree (e.injective he.symm))⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

def menu (m : ℕ) (cs : List Cipher) := (targets m cs).choose

theorem listed (m : ℕ) (cs : List Cipher) (hn : cs.length ≤ m) (x : Cipher)
    (h : ¬ Stride.Shiftable ⟨cs,x⟩) : ∃ i, marks x = menu m cs i :=
  (targets m cs).choose_spec hn x h
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
