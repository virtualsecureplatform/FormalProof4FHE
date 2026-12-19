module
public import FormalProof4FHE.TFHE.PBSRectangleBalance
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
abbrev Quad := Fin 4 × Fin 4 × Fin 4 × Fin 4
def val (j : Fin 4) : ℤ := j.val - (2:ℤ)

def legal (top : Bool) (q : Quad) : Bool :=
  let a := val q.1
  let b := val q.2.1
  let c := val q.2.2.1
  let d := val q.2.2.2
  decide ((if top then alternating a b c d % 4 = 0 else alternating a b c d = 0) ∧
    alternating (high a) (high b) (high c) (high d) % 2 = 0)

abbrev Choices (top : Bool) := {q : Quad // legal top q = true}

/-- Exact counts, including the top digit where wraparound is possible. -/
theorem choices (top : Bool) : Fintype.card (Choices top) = if top then 40 else 32 := by
  unfold Choices
  rw [Fintype.card_subtype]
  cases top <;> decide +kernel

abbrev Code := ∀ r : Fin 7, Choices (decide (r.val = 6))

theorem codes : Fintype.card Code = 32^6 * 40 := by
  simp only [Code,Fintype.card_pi,choices]
  norm_num [Fin.prod_univ_succ]
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
