module
public import FormalProof4FHE.TFHE.PBSParallelMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame advanceState)
variable (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => Merge.keys rows

theorem from_rows {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Key → α → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k r, (𝔼 c, 𝔼 A, 𝔼 V, flag (P (k,A,V,r) c)) ≤ b) :
    (𝔼 c, (μ).real {k | P k c}) ≤ b := by
  have he (c) : (μ).real {k | P k c} =
      𝔼 k, (History.law rows).real {w | P (k,w) c} :=
    Coupled.mean_left _ (fun k w => P (k,w) c)
  simp only [he]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun k _ => ?_
  have ha := Coupled.avg_flag (rowDist rows)
    (fun (z : α × RingTape × SwitchMasks) r => P (k,z.2.1,z.2.2,r) z.1) hb
      (fun r => by
        rw [←Finset.univ_product_univ,Finset.expect_product]
        simp only [←Finset.univ_product_univ,Finset.expect_product]
        exact h k r)
  rw [←Finset.univ_product_univ,Finset.expect_product] at ha
  refine le_trans (le_of_eq ?_) ha
  apply Finset.expect_congr rfl
  intro c _
  rw [History.law,Coupled.mean_left (dist rows) (fun R q => P (k,R,q) c),
    ← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_congr rfl fun R _ => Coupled.mean_left (rowDist rows)
    (fun W r => P (k,R,W,r) c)

theorem missed : Backward.mass μ (fun k a => ¬admitted t k a) ≤ 1/2^1238 := by
  rw [Backward.from_keys]
  apply from_rows _ _ (by positivity)
  intro k r
  simp only [admitted,Fintype.expect_const]
  rw [Finset.expect_comm]
  exact lost t k r

/-- Same-key second moment after two transitions of the self-NAND state.
The excluded part has a separate additive bound in `missed`. -/
theorem moment :
    Merge.moment μ (uniform Frame) (admitted t) (double t) ≤ 2^45 := by
  have he := from_rows rows (hit t) (by unfold cap;positivity) (row_bound t)
  rw [Merge.exchange _ (hit t)] at he
  rw [Merge.moment,Merge.split _ _ (fun k => Merge.together (admitted t k) (double t k)),
    ←uniform_prod]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ he) (by positivity)) ?_
  · refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rw [← uniform_mean]
    exact le_rfl
  simp only [Frame,Transport.Angles,RoundIdx,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,show stock.n = 630 by rfl]
  norm_num [cap]
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
