module
public import FormalProof4FHE.TFHE.PBSDormantAngles
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Child) (reuse : Bool)
  (v : Prefix) (W : SwitchMasks)

theorem good_pair (u : Prefix) (he : ¬ aligned s t r a W false 0 u)
    (hd : ¬ aligned s t r a W true (turn s t r b W v) u) :
    (𝔼 R, flag (¬ live (withRing s R) t r a b reuse (u,v,W))) ≤ 1/2^69 := by
  let p := branchTrial s t r a u W
  let q := branchTrial s t r b v W
  have h := started_early s t r a W u he
  have hs (n : ℕ) (hn : 8 ≤ n) : p.started n := by
    obtain ⟨i,hi,hl⟩ := h
    exact ⟨i,lt_of_lt_of_le hi hn,hl⟩
  cases reuse with
  | true =>
    have ht := fixed_bound p p rfl (Or.inl ⟨rfl,hs stock.n (by change 8 ≤ 630; decide)⟩)
    simp only [live,parent,pair,ite_true,fixed_output]
    exact ht
  | false =>
    unfold aligned at hd
    replace hd := not_forall.mp hd
    obtain ⟨i,hi⟩ := hd
    have hm : mismatch p q (pos true i) := hi
    have hk : p.addr.key = q.addr.key :=
      Eq.trans (show p.addr.key = s.key from rfl) (show s.key = q.addr.key from rfl)
    have ht := fixed_bound p q hk
      (Or.inr ⟨pos true i,hs (pos true i).val (Nat.le_add_left 8 i.val),hm⟩)
    simp only [live,parent,pair,Bool.false_eq_true,ite_false,fixed_output]
    exact ht

theorem average_pair :
    (𝔼 u, 𝔼 R, flag (¬ live (withRing s R) t r a b reuse (u,v,W))) ≤ 1/2^68 := by
  let A := aligned s t r a W false 0
  let B := aligned s t r a W true (turn s t r b W v)
  refine le_trans (b := 𝔼 u, (flag (A u) + flag (B u) + 1/2^69)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    have top : (𝔼 R, flag (¬ live (withRing s R) t r a b reuse (u,v,W))) ≤ 1 := by
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    by_cases h : A u ∨ B u
    · have he := flag_union (p := A u ∨ B u) (q := A u) (r := B u) id
      rw [flag_true h] at he
      exact top.trans (he.trans (le_add_of_nonneg_right (by norm_num)))
    exact (good_pair s t r a b reuse v W u (not_or.mp h).1 (not_or.mp h).2).trans
      (le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _)))
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (add_le_add (eight s t r a W false 0)
    (eight s t r a W true (turn s t r b W v))) _).trans (by norm_num)

theorem mask_bound :
    (𝔼 R, 𝔼 w, flag (¬ live (withRing s R) t r a b reuse w)) ≤ 1/2^68 := by
  rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  exact average_pair s t r a b reuse z.1 z.2

variable (i j k l : Bool) (rows : RowLaws stock)

theorem inactive_bound :
    (law rows).real {w | ¬ enabled t reuse i j k l w} ≤ 1/2^68 := by
  have hs : MeasurePreserving Prod.swap ((noises rows).prod (uniform Random)) (law rows) :=
    Measure.measurePreserving_swap
  rw [← hs.hasLaw.measureReal_eq (p := fun w => ¬ enabled t reuse i j k l w)
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  intro e
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro f _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact mask_bound (setup f) t e.1 (branch f e false i j) (branch f e true k l) reuse

end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
