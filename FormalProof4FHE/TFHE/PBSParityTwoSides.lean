module
public import FormalProof4FHE.TFHE.PBSParityAbsolute
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

theorem upper_mean (a b : Hybrid.Base n → ℝ) (h : ∀ x, |a x| ≤ b x) :
    |Hybrid.mean rows a| ≤ Hybrid.mean rows b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h x) measureReal_nonneg

theorem control (hl : Fiber.linked (tail ++ [o])) (hn : tail.length ≤ 5516) :
    |Hybrid.response t d bits rows os o tail| ≤ charge tail.length := by
  let u := Hybrid.source bits
  let Q := fun (x : Hybrid.Base n) (g : Registers) =>
    𝔼 W, flag (disrupted (secret x.1.1) t (x.1.2.1,W,x.1.2.2) g o tail)
  choose G hG using fun x : Hybrid.Base n =>
    extreme t d x.1 u (Hybrid.input bits x) os (Q x) (fun _ =>
      Finset.expect_nonneg fun _ _ => flag_nonneg _)
  have hs := average t rows o tail G hl hn
  rw [Hybrid.probability] at hs
  refine (upper_mean rows _ (fun x => Q x (G x)) ?_).trans hs
  exact fun x => (compare t d x.1 u (Hybrid.input bits x) os
    (fun g => absolute t d x.1 (logic u os) g o tail)).trans (hG x)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
