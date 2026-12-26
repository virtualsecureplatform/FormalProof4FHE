module
public import FormalProof4FHE.TFHE.PBSDoubleReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

variable (k : Secret) (t : Twiddles) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
  (r : RowWords) (m : MasksIn 1) (R : RingTape)

def rejects (W : SwitchMasks) :=
  let x := Tree.leaf (inputs bits k (m,e) 0)
  ¬ active (firstQuery k bits e m) ∨ ¬ Free (record (withRing (secret k) R) t r (.gate x x) (.gate x x) W)

theorem fails_test (W : SwitchMasks) (h : rejects k t bits e r m R W)
    (_ha : active (firstQuery k bits e m)) :
    let x := Tree.leaf (inputs bits k (m,e) 0)
    let c := run (withRing (secret k) R) t r W (.gate x x)
    ¬ Free ⟨[firstQuery k bits e m,firstQuery k bits e m],Native.combine .nand c c⟩ := by
  intro x c hf
  exact (h.resolve_left (not_not.mpr _ha)) hf

theorem dominated (ha : active (firstQuery k bits e m)) :
    (𝔼 W, flag (rejects k t bits e r m R W)) ≤
      𝔼 u, flag (∃ z, conflict t r u z k bits e m R) := by
  let x := Tree.leaf (inputs bits k (m,e) 0)
  let s := withRing (secret k) R
  refine le_trans ?_ (dominate s t r x x
    (fun u => flag (∃ z, conflict t r u z k bits e m R)) (fun _ => flag_nonneg _))
  apply Finset.expect_le_expect
  intro W _
  have hf : Free (record s t r x x W) := available _ ha
  rw [flag_true hf,one_mul]
  apply monoFlag
  intro h
  obtain ⟨j,hj⟩ := reproduce (secret k) t R r x x W
  let v := observed s t r x x W
  have ht : ¬ Free ⟨[firstQuery k bits e m,firstQuery k bits e m],result (secret k) t r v j R⟩ := by
    have hh := fails_test k t bits e r m R W h ha
    change ¬ Free ⟨_,Native.combine .nand (run s t r W (.gate x x)) (run s t r W (.gate x x))⟩ at hh
    rw [show run s t r W (.gate x x) = candidate (secret k) t R r (.gate x x) v j from hj] at hh
    exact hh
  exact ⟨j,or_iff_not_imp_left.mpr fun hn => matching _ _ (not_not.mp hn) ht⟩

theorem average :
    (𝔼 a, 𝔼 U, 𝔼 W, flag (rejects k t bits e r a U W)) ≤ 1/2^55 := by
  refine le_trans (b := 𝔼 a : MasksIn 1, (flag (smallSum a 0 0) +
    𝔼 U, 𝔼 u, flag (∃ z, conflict t r u z k bits e a U))) ?_ ?_
  · apply Finset.expect_le_expect
    intro a _
    by_cases ha : active (firstQuery k bits e a)
    · refine le_trans ?_ (le_add_of_nonneg_left (flag_nonneg _))
      exact Finset.expect_le_expect fun U _ => dominated k t bits e r a U ha
    have hp : smallSum a 0 0 := inactive_small (secret k) a 0 0
      (Shared.Circuit.source bits 0) (Shared.Circuit.source bits 0) (e 0) (e 0) ha
    rw [flag_true hp]
    refine le_trans ?_ (le_add_of_nonneg_right
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _))
    apply Finset.expect_le Finset.univ_nonempty
    intro U _
    apply Finset.expect_le Finset.univ_nonempty
    intro W _
    unfold flag
    split <;> norm_num
  rw [Finset.expect_add_distrib]
  have hs := small_bound (0 : Fin 1) 0
  rw [uniform_mean] at hs
  refine (add_le_add hs ?_).trans (by norm_num : (1:ℝ)/2^80 + 1/2^56 ≤ 1/2^55)
  rw [Finset.expect_comm]
  conv_lhs =>
    arg 2
    ext U
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  exact any_cell t r k bits e

abbrev Rearranged := ((Fin 1 → Word) × RowWords) × MasksIn 1 × RingTape × SwitchMasks
def reorder : Rearranged ≃ Inputs 1 × Sample where
  toFun
    | ((e,r),m,R,W) => ((m,e),R,W,r)
  invFun
    | ((m,e),R,W,r) => ((e,r),m,R,W)
  left_inv _ := rfl
  right_inv _ := rfl

variable (rows : RowLaws stock)
def noise := (Measure.pi (fun _ : Fin 1 => operand rows)).prod (rowDist rows)
instance noiseProb : IsProbabilityMeasure (noise rows) := by unfold noise; infer_instance

theorem reordered : HasLaw reorder ((inputLaw rows 1).prod (law rows))
    ((noise rows).prod (uniform (MasksIn 1 × RingTape × SwitchMasks))) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨⟨m,e⟩,R,W,x⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show reorder ⁻¹' {((m,e),R,W,x)} = {reorder.symm ((m,e),R,W,x)} by
      ext a; exact reorder.eq_symm_apply.symm]
  rw [uniform_prod (α := MasksIn 1),uniform_prod (α := RingTape)]
  simp only [noise,inputLaw,law,dist,reorder,Equiv.coe_fn_symm_mk,← Set.singleton_prod_singleton,
    Measure.prod_prod]
  ac_rfl

def blocked (v : Batch 1) :=
  let a := tree (inputs bits v.1 v.2.1) (chain 1) 0
  ¬ active (firstQuery v.1 bits v.2.1.2 v.2.1.1) ∨ ¬ Free (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 a a v.2.2.2.1)

theorem blocked_bound :
    (stockLaw rows 1).real (Set.ofPred (blocked t bits)) ≤ 1/2^55 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (reordered rows).measureReal_eq (p := fun z => blocked t bits (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨u,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (average q t bits u x)
  apply Finset.expect_le_expect
  intro a _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl

theorem remaining_blocked (v : Batch 1) (h : remaining t bits (chain 2) v)
    : blocked t bits v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have ha := not_not.mp hn
  intro hf
  have hp := h.2.2
  rw [show chain 2 = (0,0)::chain 1 by rfl,pending] at hp
  apply (hp.resolve_left (no_pending t bits (chain 1) _ ⟨⟨le_rfl,le_rfl⟩,trivial⟩)).2.2.2.2
  exact Or.inl ⟨hf,Or.inr ⟨available _ ha,Or.inl rfl⟩⟩

theorem remaining_bound :
    (stockLaw rows 1).real (Set.ofPred (remaining t bits (chain 2))) ≤ 1/2^55 := by
  exact (measureReal_mono (fun v h => remaining_blocked t bits v h)).trans
    (blocked_bound t bits rows)

theorem twice :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain 2))) ≤ 1/2^40 := by
  refine (stock_bound t bits rows (chain 2) (by decide) (by decide)).trans
    ((add_le_add_right (remaining_bound t bits rows) _).trans ?_)
  rw [chain,List.length_replicate]
  norm_num

/-- A later first failure must occur before the first labeled recurrence. -/
def later (d : ℕ) (v : Batch 1) :=
  let z := secret v.1
  let l := Shared.Circuit.source bits
  let u := inputs bits v.1 v.2.1
  ∃ m, 2 ≤ m ∧ m < d ∧ unresolved z t v.2.2 l u (chain m) (0,0) ∧
    Set.InjOn (tag z t v.2.2 l u) (Set.Iic m)

theorem prefix_event (d : ℕ) (v : Batch 1) (h : excess t bits (chain d) v) :
    remaining t bits (chain 2) v ∨ later t bits d v := by
  obtain ⟨m,hm,hu,hd⟩ := chain_witness t bits v d h
  by_cases he : 2 ≤ m
  · exact Or.inr ⟨m,he,hm,hu,hd⟩
  have hx : m = 1 := by
    by_cases hz : m = 0
    · subst m
      exact (hu.1 ⟨le_rfl,le_rfl⟩).elim
    omega
  subst m
  left
  refine ⟨h.1.1,h.1.2.1,?_⟩
  rw [show chain 2 = (0,0)::chain 1 by rfl,pending]
  exact Or.inr ⟨hu.1,novel _ _ _ _ _ _ _ hu.2.1 hu.2.2.1,hu.2.1,hu.2.2.1,hu.2.2.2.1⟩

theorem continuation (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain (d+2)))) ≤
    ((d:ℝ)+2) * (2973/2^53) + ((d:ℝ)+1) * (4921/2^53) + 1/2^55 +
    (stockLaw rows 1).real (Set.ofPred (later t bits (d+2))) := by
  have hl : (chain (d+2)).length = d+2 := List.length_replicate
  have he := excess_bound t bits rows (chain (d+2)) (by omega) (by omega)
  rw [hl,chain_count (d+1)] at he
  push_cast at he
  rw [add_assoc _ (1/2^55)]
  refine he.trans (add_le_add_right ?_ _)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (remaining_bound t bits rows) (le_refl _)))
  exact fun v hv => prefix_event t bits (d+2) v hv

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
