module
public import FormalProof4FHE.TFHE.PBSBasinProduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant
set_option exponentiation.threshold 8192
open Merge (representative)

abbrev Draw := Fin 92 → Bin
def scatter (u : Draw) : Bins := fun i => u ⟨i.val%92,by omega⟩

theorem at_point (l : Bool) (u : Draw) (i : Fin 92) :
    scatter u (Fiber.point l i) = u i := by
  unfold scatter
  congr 1
  apply Fin.ext
  simp only [Fiber.point,Fin.val_mk]
  split <;> omega

theorem aligned (l : Bool) (m : RoundIdx → ℤ) :
    (𝔼 z : Bins, flag (Fiber.aligned l m (representative z))) ≤ 1/2^920 := by
  apply perm_bound _ (fun y : Draw => Equiv.addRight (scatter y))
  intro u
  let P := fun (i : Fin 92) (a : Bin) => agrees (m (Fiber.point l i)) (u (Fiber.point l i) + a)
  have hh (i : Fin 92) : (𝔼 x, flag (P i x)) ≤ 2/2049 :=
    (Fintype.expect_equiv (Equiv.addLeft (u (Fiber.point l i))) _
      (fun z => flag (agrees (m (Fiber.point l i)) z)) (fun _ => rfl)).le.trans (two _)
  refine le_trans ?_ ((Fiber.product_flag P _ hh).trans ?_)
  · apply Finset.expect_le_expect
    intro v _
    apply monoFlag
    intro h i
    have he : (Edge.θ (representative (u + scatter v)) (Fiber.point l i) - m (Fiber.point l i)) % 2048 = 0 := h i
    rw [digit,Pi.add_apply,at_point] at he
    exact he
  rw [Fintype.card_fin]
  norm_num
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
