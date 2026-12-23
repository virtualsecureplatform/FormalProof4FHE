module
public import FormalProof4FHE.TFHE.PBSNarrowPositions
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

abbrev Book := Suffix → Rectangle.Code × Places
abbrev Ticket := Space × Space × Space

def target (t : Book) (j : Rectangle.Quad → Fin 4) (p : ℤ × ℤ × ℤ → ℤ) (i : Suffix) : ℤ :=
  Rectangle.reconstruct (t i).1 j + p (positions (t i).2) - 153442

def allowed (t : Book) (u v w : Space) :=
  (∀ i, -((u i).val:ℤ) ≡ target t Prod.fst Prod.fst i [ZMOD 2^32]) ∧
  (∀ i, -((u i).val:ℤ) - (w i).val ≡
    target t (fun q => q.2.1) (fun q => q.2.1) i [ZMOD 2^32]) ∧
  (∀ i, -((v i).val:ℤ) ≡ target t (fun q => q.2.2.1) (fun q => q.2.2) i [ZMOD 2^32])

def covered (u v w : Space) := ∃ t, allowed t u v w

theorem recover (u v : Space) (h : ∀ i, -((u i).val:ℤ) ≡ -((v i).val:ℤ) [ZMOD 2^32]) :
    u = v := by
  funext i
  apply Fin.ext
  have he := h i
  norm_num [Int.ModEq] at he
  omega

theorem unique (t : Book) (a b : Ticket)
    (ha : allowed t a.1 a.2.1 a.2.2) (hb : allowed t b.1 b.2.1 b.2.2) :
    a = b := by
  rcases a with ⟨u,v,w⟩
  rcases b with ⟨x,y,z⟩
  have hu : u = x := recover _ _ fun i => (ha.1 i).trans (hb.1 i).symm
  subst x
  refine Prod.ext rfl (Prod.ext (recover _ _ fun i => (ha.2.2 i).trans (hb.2.2 i).symm) ?_)
  apply recover
  intro i
  have he : -((u i).val:ℤ) - (w i).val ≡ -((u i).val:ℤ) - (z i).val [ZMOD 2^32] :=
    (ha.2.1 i).trans (hb.2.1 i).symm
  simp only [Int.ModEq] at he ⊢
  omega

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
