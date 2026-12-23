module
public import FormalProof4FHE.TFHE.PBSBundleCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open CellShift (sample spread norm2)
open Priority (rate)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
    (a : Cipher) (cs : List Cipher) (k : ℕ) (R : RingTape)

def hit (j : Fin 2048) (u : Vector) :=
  Cascade.stall k cs (History.combine reuse
    (Layer.output s t r u (CellShift.index s j u) R) a)

theorem cell (j : Fin 2048) :
    (𝔼 u, flag (hit s t r reuse a cs k R j u)) ^ 2 ≤
      norm2 (sample s t r (CellShift.index s j) reuse R) *
        (price k * CellShift.volume) := by
  by_cases h : Priority.height cs ≤ k
  · let P := fun U u => hit s t r reuse a cs k U j u
    let Q := fun (_ : RingTape) y => cover cs reuse a y
    have he (u) (hh : P R u) (d) :
        Q R (sample s t r (CellShift.index s j) reuse R u + spread d) :=
      contain cs reuse _ _ hh.2 d
    refine le_trans (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ => flag_nonneg _))
      (CellShift.transfer_at (sample s t r (CellShift.index s j) reuse) P Q R he) 2) ?_
    refine (Smooth.cauchy _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (CellShift.norm_nonneg _)
    refine le_trans ?_ (volume cs reuse a h)
    apply Finset.expect_le_expect
    intro y _
    unfold Q flag
    split <;> norm_num
  have he (u) : ¬hit s t r reuse a cs k R j u := fun hh => h hh.1
  simp only [flag_false (he _),Fintype.expect_const,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow]
  exact mul_nonneg (CellShift.norm_nonneg _)
    (mul_nonneg (price_pos _).le (by unfold CellShift.volume; positivity))

theorem local_rate (j : Fin 2048) :
    (𝔼 u, flag (hit s t r reuse a cs k R j u ∨ hit s t r reuse a cs k R (j-1) u)) ≤
      rate s t r reuse (price k) R := by
  let f := fun q => 𝔼 u, flag (hit s t r reuse a cs k R q u)
  refine le_trans (b := f j + f (j-1)) ?_ ?_
  · unfold f
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  apply Real.le_sqrt_of_sq_le
  refine (Priority.angle_sum f j).trans ?_
  rw [Priority.energy]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => cell s t r reuse a cs k R j))
    (by norm_num)
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
