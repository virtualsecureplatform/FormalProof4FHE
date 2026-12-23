module
public import FormalProof4FHE.TFHE.PBSSliceCellFrame
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.SliceCell
open Double Triple.Dormant
variable (s : Setup stock) (p : Z) (u : Vector) (i : RoundIdx)
  (b : Bin) (r : Low)

def label (w : Z) : Bin × Bool :=
  let z := level (base s p u i (bin w)) (rest u i) (s.key i)
  (bin w,decide (z (low w) = z 0))

theorem recover {v w : Z} (h : label s p u i v = label s p u i w) :
    read s p u i v = read s p u i w := by
  have hb : bin v = bin w := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  simp only [label,hb,decide_eq_decide] at he
  have hu := move (base s p u i (bin w)) (rest u i) (s.key i) (Fin.zero_le (low v))
  have hv := move (base s p u i (bin w)) (rest u i) (s.key i) (Fin.zero_le (low w))
  refine Eq.trans ?_ (congrArg (read s p u i) (restore w))
  rw [equal]
  exact ⟨hb, by omega⟩

theorem image_bound {α β γ : Type} [Fintype α] [Fintype β] [Nonempty α]
    [DecidableEq γ] (f : α → β) (r : α → γ)
    (h : ∀ {v w}, f v = f w → r v = r w) :
    (Finset.univ.image r).card ≤ Fintype.card β := by
  classical
  let g (v : β) := if p : ∃ w, f w = v then r p.choose else r (Classical.arbitrary _)
  have hx : Finset.univ.image r ⊆ Finset.univ.image g := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨f w,Finset.mem_univ _,?_⟩
    have hp : ∃ y, f y = f w := ⟨w,rfl⟩
    rw [show g (f w) = r hp.choose from dite_eq_left hp]
    exact h hp.choose_spec
  exact (Finset.card_le_card hx).trans (Finset.card_image_le.trans (Finset.card_univ.le))

/-- The 11-bit cyclic bin and one further bit determine the entire frame
when all other words are fixed. -/
theorem count :
    (Finset.univ.image (read s p u i)).card ≤ 4096 := by
  refine (image_bound (label s p u i) _ (fun h => recover s p u i h)).trans ?_
  simp [Fintype.card_prod,Bin]
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
