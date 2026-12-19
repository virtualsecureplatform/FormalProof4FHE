module
public import FormalProof4FHE.TFHE.PBSThirdPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

variable (t : Twiddles) (bits : Fin 1 → Bool)

/-- The third switch mask cannot be translated freely while preserving
the first two responses. The first two translations are available. -/
def stuck (v : Batch 1) :=
  let c := tree (inputs bits v.1 v.2.1) (chain 2) 0
  ¬ blocked t bits v ∧
    ¬ Free (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 c c v.2.2.2.1)

variable (k : Secret) (e : Fin 1 → Word) (r : RowWords) (m : MasksIn 1) (R : RingTape)

theorem stuck_domination :
    (𝔼 W, flag (stuck t bits (k,(m,e),R,W,r))) ≤
    𝔼 v, 𝔼 u, flag (possibleRelation t r k bits e u v R m) := by
  let x := inputs bits k (m,e) 0
  let a := Tree.leaf x
  let b := Tree.gate a a
  let c := Tree.gate b b
  let S := withRing (secret k) R
  let P := fun l z => badRelation k bits e m
    (Native.combine .nand l l) (Native.combine .nand z z)
  refine le_trans ?_ (peel_pair t r (secret k) R x P)
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  rintro ⟨hb,hz⟩
  have hx : active (firstQuery k bits e m) := not_not.mp (not_or.mp hb).1
  have hy : Free (record S t r b b W) := not_not.mp (not_or.mp hb).2
  refine ⟨available _ hx,hy,?_⟩
  apply alternatives (firstQuery k bits e m) (query S t r b b W) (query S t r c c W) hx hy
  rintro ⟨d,hd,he⟩
  refine hz ⟨d,?_,he⟩
  change ∀ u ∈ past S t r W c ++ past S t r W c, coeff u d = 0
  intro u hu
  have hh : u ∈ past S t r W c := (List.mem_append.mp hu).elim id id
  apply hd
  change u ∈ [query S t r a a W,query S t r b b W]
  simp only [c,b,a,past,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,
    or_false,or_self] at hh ⊢
  exact hh.symm

theorem swap_four {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f a b c d) = 𝔼 c, 𝔼 d, 𝔼 b, 𝔼 a, f a b c d := by
  have inner (a : A) : (𝔼 b, 𝔼 c, 𝔼 d, f a b c d) = 𝔼 c, 𝔼 d, 𝔼 b, f a b c d := by
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  simp only [inner]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro c _
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _

theorem stuck_average :
    (𝔼 a, 𝔼 U, 𝔼 W, flag (stuck t bits (k,(a,e),U,W,r))) ≤ 513/2^54 := by
  refine le_trans (Finset.expect_le_expect fun a _ =>
    Finset.expect_le_expect fun U _ => stuck_domination t bits k e r a U) ?_
  rw [swap_four]
  exact all_cells t r k bits e

variable (rows : RowLaws stock)
theorem stuck_bound :
    (stockLaw rows 1).real (Set.ofPred (stuck t bits)) ≤ 513/2^54 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (reordered rows).measureReal_eq (p := fun z => stuck t bits (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨u,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (stuck_average t bits q u x)
  apply Finset.expect_le_expect
  intro a _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl

theorem third_case (v : Batch 1) (h : remaining t bits (chain 3) v) :
    blocked t bits v ∨ stuck t bits v := by
  apply or_iff_not_imp_left.mpr
  intro hb
  refine ⟨hb,fun hz => ?_⟩
  have hp := h.2.2
  rw [show chain 3 = (0,0)::chain 2 by rfl,pending] at hp
  rcases hp with hp|⟨_,_,_,_,ht⟩
  · exact hb (remaining_blocked t bits v ⟨h.1,h.2.1,hp⟩)
  exact ht (Or.inl ⟨hz,Or.inr ⟨not_not.mp (not_or.mp hb).2,Or.inl rfl⟩⟩)

theorem remaining_three :
    (stockLaw rows 1).real (Set.ofPred (remaining t bits (chain 3))) ≤ 514/2^54 := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (blocked_bound t bits rows) (stuck_bound t bits rows)).trans (by norm_num)))
  exact fun v h => third_case t bits v h

theorem heavy_bound :
    (stockLaw rows 1).real (Set.ofPred (heavy t bits)) ≤ 513/2^54 := by
  refine (measureReal_mono ?_).trans (stuck_bound t bits rows)
  exact fun v h => (third_case t bits v h.1).resolve_left h.2.1

/-- The input and all three NAND outputs under one key share a single
failure budget. There are no intermediate distributional premises. -/
theorem thrice :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain 3))) ≤ 1/2^40 := by
  have ha : (1:ℝ)/2^630 ≤ 1/2^80 := by gcongr <;> norm_num
  refine (circuit_bound rows t bits (chain 3)).trans ((add_le_add
    (add_le_add_left (add_le_add_left (add_le_add_right ha _) _) _)
    ((residual_bound t bits rows (chain 3)).trans
      (add_le_add_right (remaining_three t bits rows) _))).trans ?_)
  rw [chain,List.length_replicate]
  norm_num

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
