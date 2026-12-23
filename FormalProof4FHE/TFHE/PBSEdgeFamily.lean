module
public import FormalProof4FHE.TFHE.PBSEdgeRare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
open Merge (Key)
theorem two_tracks (v : Vector) : (𝔼 u, flag (compatible v u)) ≤ 2/2^6930 := by
  refine (Four.sum_bound (fun a u => Signed.tracks (target v a) u)
    (fun a => Signed.tracks_bound _)).trans ?_
  norm_num

variable (t : Twiddles) (rows : RowLaws stock) (k : Secret)
local notation "C" => ((2:ℝ)/2^6930 + 1/2^7245)

def exceptionalPair (a : Key) (p : Vector × Vector) :=
  compatible p.2 p.1 ∨ ∃ h : Fin 2048 × Fin 2048,
    residual (secret a.1) t a.2.2.2 h.1 h.2 p.2 p.1 a.2.1 a.2.2.1

theorem for_rows (r : RowWords) :
    (𝔼 a : Coincide.Draw, flag (exceptionalPair t (k,a.2.1,a.2.2,r) a.1)) ≤ C := by
  let P (h : Fin 2048 × Fin 2048) (a : Coincide.Draw) :=
    residual (secret k) t r h.1 h.2 a.1.2 a.1.1 a.2.1 a.2.2
  have hb (h : Fin 2048 × Fin 2048) :
      (𝔼 a, flag (P h a)) ≤ 1/2^7267 := by
    simp only [← Finset.univ_product_univ,Finset.expect_product]
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun v _ =>
      rare (secret k) t r h.1 h.2 v
  have hu : (𝔼 a : Coincide.Draw, flag (compatible a.1.2 a.1.1)) ≤ 2/2^6930 := by
    simp only [← Finset.univ_product_univ,Finset.expect_product,Fintype.expect_const]
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun v _ => two_tracks v
  have he := add_le_add hu ((Four.sum_bound P hb).trans
    (show _ ≤ (1:ℝ)/2^7245 by rw [Fintype.card_prod,Fintype.card_fin];norm_num))
  rw [←Finset.expect_add_distrib] at he
  refine le_trans ?_ he
  exact Finset.expect_le_expect fun _ _ => flag_union id

theorem for_secret :
    (𝔼 p, (History.law rows).real {w | exceptionalPair t (k,w) p}) ≤ C := by
  have h := Coupled.avg_flag (rowDist rows)
    (fun (a : Coincide.Draw) r => exceptionalPair t (k,a.2.1,a.2.2,r) a.1) (by positivity)
    (for_rows t k)
  rw [← Finset.univ_product_univ,Finset.expect_product] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.expect_congr rfl
  intro p _
  rw [History.law,Coupled.mean_left (dist rows) (fun R q => exceptionalPair t (k,R,q) p),
    ← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_congr rfl fun R _ => Coupled.mean_left (rowDist rows)
    (fun W r => exceptionalPair t (k,R,W,r) p)

theorem average :
    (𝔼 p, (Merge.keys rows).real {k | exceptionalPair t k p}) ≤ C := by
  have he (p) : (Merge.keys rows).real {k | exceptionalPair t k p} =
      𝔼 k, (History.law rows).real {w | exceptionalPair t (k,w) p} :=
    Coupled.mean_left _ (fun k w => exceptionalPair t (k,w) p)
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun k _ => for_secret t rows k
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
