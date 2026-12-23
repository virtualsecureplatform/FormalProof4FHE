module
public import FormalProof4FHE.TFHE.PBSMosaicCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

def region (z : Index → ℤ) (v : Poly) :=
  ∀ i, small (radius i) (scale i * v (-i) + z i)

/-- All 1024 mask coordinates are counted in one translation of the same polynomial.
The larger interval is used only on the first 630 extracted words. -/
theorem volume {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f)
    (z : Index → ℤ) : (𝔼 a, flag (region z (f a))) ≤ 1/2^6956 := by
  obtain ⟨g,hg⟩ := h
  let G := fun (y : Index → Point) (i : Index) => units (-i) * ((y (-i)).val:ℤ)
  choose e he using fun y => hg (G y)
  apply perm_bound _ e
  intro a
  let P := fun (i : Index) (j : Point) =>
    small (radius i + 136) (scale i * g a (-i) + z i + 512*j.val)
  refine le_trans (b := 𝔼 y : Index → Point, flag (∀ i, P i (y i))) ?_ ?_
  · apply Finset.expect_le_expect
    intro y _
    apply monoFlag
    intro hy i
    obtain ⟨δ,hd,hv⟩ := he y a (-i)
    simp only [G,neg_neg] at hv
    exact permit _ _ _ _ _ _ hd hv (hy i)
  rw [mixed]
  refine (Finset.prod_le_prod₀
    (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _) ?_).trans cost
  intro i _
  apply points
  unfold count radius
  split <;> norm_num
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
