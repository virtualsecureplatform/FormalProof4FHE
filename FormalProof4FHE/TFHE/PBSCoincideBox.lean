module
public import FormalProof4FHE.TFHE.PBSCoincideDigits
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000

/-- Doubled masks are measured modulo the 32-bit torus. -/
def box (x : Poly) := ∀ i, small 4194304 (2*x i)

def offset (a : Fin 2) := 2097152 + (a.val:ℤ)*2147483648

theorem side (x : ℤ) (h : small 4194304 (2*x)) :
    ∃ a : Fin 2, Smooth.band 4194305 (x + offset a) := by
  obtain ⟨e,he,hm⟩ := h
  rw [abs_le] at he
  have he' : 0 ≤ e + 4194304 := by omega
  have he'' : e + 4194304 < 8388609 := by omega
  rcases lt_or_ge ((x+2097152)%4294967296) 2147483648 with hl|hl
  · refine ⟨0,(x+2097152)%4294967296,?_,?_,?_⟩ <;>
      norm_num [offset,Int.ModEq] at hm ⊢ <;> omega
  refine ⟨1,(x+2097152+2147483648)%4294967296,?_,?_,?_⟩ <;>
    norm_num [offset,Int.ModEq] at hm ⊢ <;> omega

theorem volume {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f) :
    (𝔼 w, flag (box (f w))) ≤ 1/2^8192 := by
  let P := fun (q : Index → Fin 2) w => ∀ i, Smooth.band 4194305 (f w i + offset (q i))
  have hb (q : Index → Fin 2) : (𝔼 w, flag (P q w)) ≤ (1/512:ℝ)^1024 := by
    refine (Smooth.grid_bound h id Function.injective_id (fun i => offset (q i))
      4194305 32769 (by decide)).trans ?_
    rw [Fintype.card_fin]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine le_trans ?_ ((Four.sum_bound P hb).trans ?_)
  · refine Finset.expect_le_expect fun w _ => monoFlag fun hw => ?_
    choose q hq using fun i => side (f w i) (hw i)
    exact ⟨q,hq⟩
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  norm_num
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
