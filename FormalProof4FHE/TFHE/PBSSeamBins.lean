module
public import FormalProof4FHE.TFHE.PBSSeamCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) {u v : Vector}
set_option exponentiation.threshold 8192

theorem size : Fintype.card (Merge.Off × Peak.Box 630) = Fintype.card Vector := by
  have h : Fintype.card (Peak.Box 630) = 32^630 := Polar.size 630 32
  rw [Fintype.card_prod,Polar.off_size,Polar.vec_size,h,←mul_pow,show (2048:ℕ)*32=65536 by decide]



def expand := Equiv.ofBijective (fun u => (bins u,Polar.code s u))
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => inject s (congrArg Prod.fst h) (congrArg Prod.snd h),size.symm⟩)

include s in
/-- Recover the exact product measure on cyclic bins. -/
theorem uniform (f : Merge.Off → ℝ) :
    (𝔼 u, f (bins u)) = 𝔼 a, f a := by
  have h := Fintype.expect_equiv (expand s) (fun u => f (bins u))
    (fun p => f p.1) (fun _ => rfl)
  simpa only [←Finset.univ_product_univ,Finset.expect_product,Fintype.expect_const] using h
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
