module
public import FormalProof4FHE.TFHE.PBSBasinMatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 18000
open Merge (representative)
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (i j : Fin 2048) (v : Bins)
local notation "A" => (fun u => refTrial s t r (representative u) i)
local notation "q" => refTrial s t r (representative v) j

theorem selected (R : RingTape) :
    (𝔼 u, flag (identical (A u) q R stock.n ∧ ¬periodic (A u) R ∧ ¬periodic q R)) ≤
      price v := by
  by_cases h : ∃ z, identical (A z) q R stock.n ∧ ¬periodic (A z) R ∧ ¬periodic q R
  · obtain ⟨z,hz⟩ := h
    refine le_trans ?_ (tracks (Edge.θ (representative z)) v ?_)
    · refine Finset.expect_le_expect fun u _ => monoFlag fun hu =>
        identify s t r i _ _ R (agree hu.1 hz.1) hu.2.1
    intro k hk
    have he := Edge.one_step s t r i j (representative v) (representative z) R hz.1 hz.2.2 k
    rw [digit v] at he
    omega
  simp only [not_exists.mp h _,flag_false not_false,Fintype.expect_const]
  exact Finset.prod_nonneg fun _ _ => positive _

theorem identical_average :
    (𝔼 u, 𝔼 R, flag (identical (A u) q R stock.n)) ≤ price v + 2/2^8169 := by
  have hm := Finset.expect_le Finset.univ_nonempty fun R _ => selected s t r i j v R
  rw [Finset.expect_comm] at hm
  have ht := add_le_add hm
    (Finset.expect_le Finset.univ_nonempty fun u _ =>
      add_le_add (periodic_bound (A u)) (periodic_bound q))
  simp only [← Finset.expect_add_distrib] at ht
  refine le_trans ?_ (ht.trans (by rw [← add_div];norm_num))
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  refine le_trans ?_ (add_le_add le_rfl (flag_union (p := periodic (A u) R ∨ periodic q R) id))
  exact flag_union fun h => or_iff_not_imp_right.mpr fun hn =>
    ⟨h,not_or.mp hn⟩
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
