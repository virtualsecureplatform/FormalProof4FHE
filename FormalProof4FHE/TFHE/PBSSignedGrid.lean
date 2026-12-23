module
public import FormalProof4FHE.TFHE.PBSSignedDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

theorem grid_points (x : ℤ) :
    (𝔼 j : Test, flag (small 262212 (x + 256*j.val))) ≤ 2049/16777216 := by
  let q : Shape := (0,fun _ => 1)
  have hc : Fiber.center q = 0 := by norm_num [Fiber.center,q]
  let P := fun b : Fin 2049 => part x (q,b)
  refine le_trans ?_ ((Four.sum_bound P (fun b =>
    Five.unique_bound _ (part_unique x (q,b)))).trans ?_)
  · apply Finset.expect_le_expect
    intro j _
    apply monoFlag
    rintro ⟨e,he,hu⟩
    rw [abs_le] at he
    let b : Fin 2049 := ⟨((e+262212)/256).toNat,by omega⟩
    exact ⟨b,e,by simpa only [hc,sub_zero] using hu,by simp only [b];omega⟩
  norm_num [Test]

theorem step_grid (reuse : Bool) (x y δ : ℤ) (j : Test) (hd : |δ| ≤ 34)
    (hv : y ≡ x + 128 * (units reuse * j.val) + δ [ZMOD 2^32])
    (h : small 262144 (factor reuse * y)) :
    small 262212 (factor reuse * x + 256*j.val) := by
  have hh : small 68 (-(factor reuse * δ)) := by
    refine ⟨_,?_,Int.ModEq.refl _⟩
    rw [abs_le] at hd ⊢
    unfold factor
    split <;> omega
  refine (h.add hh).of_eq ?_ (by decide)
  refine Int.ModEq.trans ?_ ((hv.mul_left _).add_right _).symm
  apply congrArg (fun z : ℤ => z % 2^32)
  cases reuse <;> norm_num [factor,units] <;> ring

theorem grid_bound {α : Type} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f) (reuse : Bool) : (𝔼 a, flag (nearAll reuse (f a))) ≤ 1/2^5121 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y => hg (Fiber.grid reuse y)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ ((product_flag (fun i (j : Test) =>
    small 262212 (factor reuse * g a (ix i) + 256*j.val)) _ (fun i => grid_points _)).trans ?_)
  · apply Finset.expect_le_expect
    intro y _
    apply monoFlag
    intro h i
    obtain ⟨δ,hd,hv⟩ := he y a (ix i)
    rw [Fiber.grid_at] at hv
    exact step_grid reuse _ _ δ _ hd hv (h i)
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
