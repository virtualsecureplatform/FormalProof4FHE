module
public import FormalProof4FHE.TFHE.PBSLifetimeChain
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

/-- An auxiliary grid for counts under measure-preserving shifts of one blind rotation
row. Each point is separated by 512 after applying the coefficient multiplier. -/
abbrev Point := Fin 8388608

def slice {n : ℕ} (x r : ℤ) (a : Fin n) (j : Point) :=
  ∃ e : ℤ, x + 512*j.val ≡ e [ZMOD 2^32] ∧ (e+r)/512 = a.val

theorem unique {n : ℕ} (x r : ℤ) (a : Fin n) (j k : Point) (hj : slice x r a j)
    (hk : slice x r a k) : j = k := by
  obtain ⟨u,hu,he⟩ := hj
  obtain ⟨v,hv,hf⟩ := hk
  have ht := hu.sub hv
  rw [show x + (512:ℤ)*j.val - (x + 512*k.val) = 512 * ((j.val:ℤ)-k.val) by ring] at ht
  norm_num [Int.ModEq] at ht
  apply Fin.ext
  omega

theorem points (x r : ℤ) (n : ℕ) (h : 2*r < 512*n) :
    (𝔼 j : Point, flag (small r (x + 512*j.val))) ≤ (n:ℝ)/8388608 := by
  refine le_trans ?_ ((Four.sum_bound (slice (n := n) x r)
    (fun a => Five.unique_bound _ (unique x r a))).trans ?_)
  · apply Finset.expect_le_expect
    intro j _
    apply monoFlag
    rintro ⟨e,he,hu⟩
    rw [abs_le] at he
    refine ⟨⟨((e+r)/512).toNat,by omega⟩,e,hu,?_⟩
    simp only
    omega
  rw [Fintype.card_fin,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

/-- Separate component budgets for the copied and key-switched coordinates. -/
theorem mixed {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → α → Prop) :
    (𝔼 y : ι → α, flag (∀ i, P i (y i))) = ∏ i, 𝔼 u, flag (P i u) := by
  have hp (y : ι → α) : flag (∀ i, P i (y i)) = ∏ i, flag (P i (y i)) := by
    by_cases hy : ∀ i, P i (y i)
    · simp [hy]
    rw [flag_false hy]
    obtain ⟨i,hi⟩ := not_forall.mp hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_false hi)).symm
  simp only [hp,Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
    Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
