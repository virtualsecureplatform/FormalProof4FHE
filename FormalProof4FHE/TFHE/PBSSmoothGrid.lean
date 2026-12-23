module
public import FormalProof4FHE.TFHE.PBSSmoothBand
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
variable {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]

theorem grid_bound {f : α → Poly} (hf : Spreads f)
    (π : ι → Index) (hπ : Function.Injective π) (z : ι → ℤ)
    (w l : ℕ) (hl : w + 68 ≤ 128*l) :
    (𝔼 a, flag (∀ i, band w (f a (π i) + z i))) ≤ ((l:ℝ)/33554432)^Fintype.card ι := by
  classical
  obtain ⟨g,hg⟩ := hf
  let G := fun (y : ι → Grid) => Function.extend π (fun i => ((y i).val:ℤ)) (0 : Poly)
  have hp (y : ι → Grid) (i : ι) : G y (π i) = (y i).val := hπ.extend_apply _ _ i
  choose e he using fun y => hg (G y)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ (product_flag (fun i (j : Grid) =>
    band (128*l) (g a (π i)+z i+34+128*j.val)) _ (fun i => count _ _))
  apply Finset.expect_le_expect
  intro y _
  apply monoFlag
  intro h i
  obtain ⟨δ,hd,hv⟩ := he y a (π i)
  rw [hp] at hv
  exact Smooth.adjust _ _ _ δ _ _ hl _ hd hv (h i)

def box (z : Suffix → ℤ) (v : Poly) := ∀ i, band 22272 (v (ix i) + z i)

set_option exponentiation.threshold 18000

theorem box_bound {f : α → Poly} (h : Spreads f) (z : Suffix → ℤ) :
    (𝔼 a, flag (box z (f a))) ≤ 1/2^6914 := by
  have he : Function.Injective ix := by
    intro i j hij
    have hu := congrArg Fin.val hij
    simp only [ix] at hu
    exact Fin.ext (Nat.succ.inj hu)
  refine (Smooth.grid_bound h ix he z 22272 175 (by decide)).trans ?_
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num

theorem tight_bound {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (Fiber.tight (f a))) ≤ 1/2^6914 := by
  refine le_trans ?_ ((Smooth.grid_bound h id Function.injective_id
    (fun _ => 60384) 120769 945 (by decide)).trans ?_)
  · apply Finset.expect_le_expect
    intro a _
    apply monoFlag
    intro hu i
    obtain ⟨e,he,hc⟩ := hu i
    rw [abs_le] at he
    exact ⟨e+60384,by omega,by omega,hc.add_right _⟩
  rw [Fintype.card_fin]
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 945/33554432) (by norm_num :
    (945:ℝ)/33554432 ≤ 1/128) _).trans ?_
  norm_num
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
