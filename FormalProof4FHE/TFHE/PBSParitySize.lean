module
public import FormalProof4FHE.TFHE.PBSParityPack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Pivot (Site Col Slot col parts total_size)
open Signed (marks Fingerprint)
open Folded (Entries price bound)
set_option exponentiation.threshold 20000

theorem local_size (s : Finset Slot) :
    (radix s:ℝ) ≤ 9/4 * (4/3:ℝ)^s.card := by
  have h : s.card ≤ 2 := by
    refine (Finset.card_le_univ s).trans ?_
    rw [Fintype.card_fin]
    decide
  unfold radix
  generalize s.card = n at *
  interval_cases n <;> norm_num

theorem count (U : Finset Col) (m : ℕ) (hn : U.card ≤ m) :
    Fintype.card (Data U) ≤ Fintype.card (Entries m) := by
  have hh : U.card ≤ 5516 := (Finset.card_le_univ U).trans (by
    simp only [Col,Site,Fintype.card_prod,Fintype.card_fin];decide)
  have hu (j : Site) : 0 ≤ (radix (parts U j):ℝ) := Nat.cast_nonneg _
  have hr := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => hu j) (fun j _ => local_size (parts U j))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,
    total_size,show Fintype.card Site = 2758 by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];rfl] at hr
  rw [Fintype.card_fin]
  refine Nat.le_floor ?_
  simp only [Data,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  exact hr.trans (Folded.bound hn hh)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
