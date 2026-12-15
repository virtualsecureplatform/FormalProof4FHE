module
public import FormalProof4FHE.HasteBoots.WhirCompactSelection
public import FormalProof4FHE.HasteBoots.WhirSelectionProfile

@[expose] public section
/-! Charge a selector only for the information shared with the
actual joint verification log. The decision uses two observed logs
and public parameters, without evaluating a recovery predicate. -/
namespace FormalProof4FHE.HasteBoots.WhirDisclosure
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace seen)
open WhirCompactSelection (event one both charge small charge_small)
open WhirSelectionProfile (View branch fiber mask bits compatible)
open WhirSelectionBits (weight)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable (f : View) (l : Trace) (c : Case) (a : ℕ)

/-- Compare in natural numbers. A repeated byte, including a hash
alias, occurs once in the intersection. -/
def admits (r : Trace) :=
  charge c * 256^(seen l ∩ seen r).card ≤
    a * ∏ i ∈ seen l ∩ seen r, (fiber f l i).card

theorem scaled (r : Trace) (ok : admits f l c a r) :
    (charge c : ENNReal) ≤ a * weight (seen l ∩ seen r) (fiber f l) := by
  have cast : (charge c : ENNReal) * 256^(seen l ∩ seen r).card ≤
      a * ∏ i ∈ seen l ∩ seen r, ((fiber f l i).card : ENNReal) := by
    unfold admits at ok
    exact_mod_cast ok
  rw [weight,Finset.prod_mul_distrib,Finset.prod_const,← mul_assoc,← ENNReal.inv_pow]
  refine le_trans ?_ (mul_le_mul_left cast _)
  rw [mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by finiteness),mul_one]

theorem pair (r : Trace) (ok : admits f l c a r) :
    law (cell r ∩ branch f l) * charge c ≤
      law (cell r) * (law (branch f l) * a) := by
  rw [WhirSelectionProfile.joint]
  split
  · have eq : weight (seen l) (fiber f l) =
        weight (seen l \ seen r) (fiber f l) * weight (seen l ∩ seen r) (fiber f l) := by
      unfold weight
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
    rw [WhirSelectionProfile.probability,eq]
    refine le_trans (mul_le_mul_right (scaled f l c a r ok) _) ?_
    exact le_of_eq (by ac_rfl)
  · rw [zero_mul]
    exact zero_le

def checked : Set World :=
  {w | w ∈ branch f l ∧ admits f l c a ((c.withMode true).trace w) ∧ w ∈ event c}

theorem local_bound :
    law (checked f l c a) ≤ law (branch f l) * (a / 2^92) := by
  have base := one c
  by_cases z : charge c = 0
  · rw [z,Nat.cast_zero,ENNReal.zero_div] at base
    exact le_trans (measure_mono (show checked f l c a ⊆ event c from fun _ h => h.2.2))
      (base.trans zero_le)
  have sub : checked f l c a ⊆
      ⋃ r ∈ (c.withMode true).residual.filter (admits f l c a), cell r ∩ branch f l := by
    rintro w ⟨bl,ok,miss⟩
    obtain ⟨r,hr,hw⟩ := (c.withMode true).cover w miss
    rw [Case.trace_eq _ r hr w hw] at ok
    exact Set.mem_iUnion₂.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,ok⟩,hw,bl⟩
  apply (ENNReal.mul_le_mul_iff_left (Nat.cast_ne_zero.mpr z : (charge c : ENNReal) ≠ 0)
    (by finiteness)).mp
  have h := (measure_mono (μ := law) sub).trans (measure_biUnion_finset_le _ _)
  refine (mul_le_mul_left h (charge c : ENNReal)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun r hr => pair f l c a r (Finset.mem_filter.mp hr).2)).trans ?_
  rw [← Finset.sum_mul]
  have ub := (Finset.sum_le_sum_of_subset (Finset.filter_subset (admits f l c a)
    (c.withMode true).residual) (f := fun r => law (cell r)))
  rw [← Case.mass] at ub
  refine (mul_le_mul_left (ub.trans base) _).trans ?_
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ac_rfl)

theorem low (width : Coordinate → ℕ) (r : Trace)
    (ok : compatible (mask width) l r)
    (budget : charge c * 2^(bits width l r) ≤ a) : admits (mask width) l c a r := by
  have h := Finset.prod_le_prod (WhirSelectionProfile.residue width l r ok)
  rw [Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at h
  unfold admits
  refine (Nat.mul_le_mul_left (charge c) h).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ budget

theorem allowance (width : Coordinate → ℕ) (r : Trace) (h : small c)
    (shared : bits width l r ≤ if c.pow18 then 4 else 3) :
    charge c * 2^(bits width l r) ≤ 4096 := by
  rw [charge_small c h]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) shared)).trans ?_
  cases mode : c.pow18 <;> decide

/-- The selector can distribute its budget after seeing its path.
The allocation is fixed before using additional information to pick a case. -/
structure Pool where
  cases : Finset Case
  allot : Case → ℕ
  budget : (∑ d ∈ cases, allot d) ≤ 4096

def single (d : Case) : Pool := ⟨{d},fun _ => 4096,by simp⟩

def bad (p : Pool) : Set World :=
  {w | ∃ d ∈ p.cases, admits f l d (p.allot d) ((d.withMode true).trace w) ∧
    ∃ b, ¬ (d.withMode b).Certified w}

theorem branch_bound (p : Pool) :
    law (branch f l ∩ bad f l p) ≤ law (branch f l) * (1 / 2^80) := by
  have sub : branch f l ∩ bad f l p ⊆ ⋃ d ∈ p.cases, checked f l d (p.allot d) := by
    rintro w ⟨bl,d,hd,ok,b,no⟩
    refine Set.mem_iUnion₂.mpr ⟨d,hd,bl,ok,both d b ?_⟩
    by_contra good
    exact no (Case.valid _ _ good)
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun d _ => local_bound f l d (p.allot d))).trans ?_))
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum]
  refine (mul_le_mul_left (Nat.cast_le.mpr p.budget) _).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirDisclosure
