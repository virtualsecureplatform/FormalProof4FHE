module
public import FormalProof4FHE.TFHE.PBSNarrowTest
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

def round (u : Word) := ((u.val:ℤ)+64)/128
def project (z : Poly) : Space := fun i => (z (ix i) : Word)

theorem close (u : Word) (g f : ℤ) (h : ∃ d, |d| ≤ 34 ∧
    f ≡ g + 128 * round u + d [ZMOD 2^32]) :
    ∃ δ : ℤ, |δ| ≤ 98 ∧ (((u + (g : Word)).val):ℤ) ≡ f + δ [ZMOD 2^32] := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨u.val-128*round u-d,?_,?_⟩
  · rw [abs_le] at hd ⊢
    unfold round
    omega
  simp only [Fin.val_add,Fin.val_intCast]
  norm_num [Int.ModEq] at he ⊢
  omega

theorem scatter (u v : Space) {α : Type} [Fintype α] [Nonempty α] (f : α → Poly)
    (hf : Spreads f) : (𝔼 a, flag (meets u v (f a))) ≤ bill u v := by
  classical
  obtain ⟨g,hg⟩ := hf
  have hi : Function.Injective ix := by
    intro i j hij
    have hu := congrArg Fin.val hij
    simp only [ix] at hu
    exact Fin.ext (Nat.succ.inj hu)
  let G := fun w : Space => Function.extend ix (fun i => round (w i)) (0 : Poly)
  have hp (w : Space) (i : Suffix) : G w (ix i) = round (w i) := hi.extend_apply _ _ i
  choose e he using fun w => hg (G w)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ (Fintype.expect_equiv (Equiv.addRight (project (g a)))
    (fun w => flag (covered u v (w+project (g a)))) (fun w => flag (covered u v w))
    (fun _ => rfl)).le
  refine Finset.expect_le_expect fun w _ => monoFlag fun h =>
    possible u v _ _ h fun i => close (w i) (g a (ix i)) _ ?_
  have hu := he w a (ix i)
  rw [hp] at hu
  exact hu

theorem test (u v : Space) : AngleCount.Test (meets u v) (bill u v) :=
  ⟨keeps _ _,scatter _ _,nonneg _ _⟩

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
