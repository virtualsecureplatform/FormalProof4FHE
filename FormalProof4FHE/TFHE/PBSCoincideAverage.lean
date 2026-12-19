module
public import FormalProof4FHE.TFHE.PBSCoincidePoint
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

variable (t : Twiddles) (rows : RowLaws stock) (k : Secret)
abbrev Draw := (Vector × Vector) × RingTape × SwitchMasks
local notation "B" => (3/(2:ℝ)^6908)

theorem for_rows (r : RowWords) :
    (𝔼 a : Draw, flag (anyCell t (k,a.2.1,a.2.2,r) a.1)) ≤ B := by
  let P (h : Fin 2048 × Fin 2048) (a : Draw) :=
    meets (secret k) r t h.1 h.2 a.1.2 a.1.1 a.2.1 a.2.2
  have hb (h : Fin 2048 × Fin 2048) :
      (𝔼 a, flag (P h a)) ≤ 3/2^6930 := by
    simp only [← Finset.univ_product_univ,Finset.expect_product]
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun v _ =>
      mean (secret k) r t h.1 h.2 v
  exact (Four.sum_bound P hb).trans (by
    rw [Fintype.card_prod,Fintype.card_fin];norm_num)

theorem for_secret :
    (𝔼 p, (History.law rows).real {w | anyCell t (k,w) p}) ≤ B := by
  have h := Coupled.avg_flag (rowDist rows)
    (fun (a : Draw) r => anyCell t (k,a.2.1,a.2.2,r) a.1) (by positivity)
    (for_rows t k)
  rw [← Finset.univ_product_univ,Finset.expect_product] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.expect_congr rfl
  intro p _
  rw [History.law,Coupled.mean_left (dist rows) (fun R q => anyCell t (k,R,q) p),
    ← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_congr rfl fun R _ => Coupled.mean_left (rowDist rows)
    (fun W r => anyCell t (k,R,W,r) p)

theorem average :
    (𝔼 p, (Merge.keys rows).real {k | anyCell t k p}) ≤ B := by
  have he (p) : (Merge.keys rows).real {k | anyCell t k p} =
      𝔼 k, (History.law rows).real {w | anyCell t (k,w) p} :=
    Coupled.mean_left _ (fun k w => anyCell t (k,w) p)
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun k _ => for_secret t rows k
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
