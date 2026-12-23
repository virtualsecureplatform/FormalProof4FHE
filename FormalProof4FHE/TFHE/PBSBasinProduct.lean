module
public import FormalProof4FHE.TFHE.PBSBasinBins
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant
open Merge (representative)

theorem factor (F : RoundIdx → Bin → ℝ) :
    (𝔼 z : Bins, ∏ i, F i (z i)) = ∏ i, 𝔼 x, F i x := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
    Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Bins, Transport.Angles,
    Fintype.card_fun,Nat.cast_pow]

def price (v : Bins) := ∏ i, weight (v i)

theorem one : (𝔼 y : Bin, weight y) ≤ 2051/2049^2 := by
  have h (m : ℕ) : (𝔼 y : Bin, flag (y.val = m)) ≤ 1/2049 := by
    simpa [Bin] using Five.unique_bound (fun y : Bin => y.val = m)
      (fun _ _ hx hy => Fin.ext (hx.trans hy.symm))
  simp only [weight,← Finset.expect_div,Finset.expect_add_distrib,Fintype.expect_const]
  linarith only [h 0,h 2048]

set_option exponentiation.threshold 20000 in
theorem average : (𝔼 v, price v) ≤ 3/2^6931 := by
  rw [show (𝔼 v, price v) = ∏ _ : RoundIdx, 𝔼 x, weight x from factor (fun _ x => weight x)]
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun x _ => positive x)
    (fun _ _ => one)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,show Fintype.card RoundIdx = 630 from Fintype.card_fin _]
  norm_num

theorem tracks (m : RoundIdx → ℤ) (v : Bins)
    (h : ∀ i, m i % 2048 = 0 → (v i).val = 0 ∨ (v i).val = 2048) :
    (𝔼 z : Bins, flag (Signed.tracks m (representative z))) ≤ price v := by
  let F := fun i x => flag (agrees (m i) x)
  refine le_trans (b := 𝔼 z : Bins, ∏ i, F i (z i)) ?_ ?_
  · apply Finset.expect_le_expect
    intro z _
    by_cases hu : Signed.tracks m (representative z)
    · have hp (i : RoundIdx) : F i (z i) = 1 := by
        apply flag_true
        have hh : (Edge.θ (representative z) i - m i) % 2048 = 0 := hu i
        rwa [digit] at hh
      simp [hp,hu]
    rw [flag_false hu]
    exact Finset.prod_nonneg fun _ _ => flag_nonneg _
  rw [factor]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
    (fun i _ => per_bin _ _ (h i))
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
