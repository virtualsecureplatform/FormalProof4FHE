module
public import FormalProof4FHE.HasteBoots.WhirNonceReuse

@[expose] public section
/-! Forget the earlier failures that share coordinates with the verifier.
Their cost is the reciprocal of their joint survival probability given
the preparation trace. Only the winning test and preparation pay by byte. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceDiscount
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace seen)
open WhirJointQueries (Seed)
open WhirAuxFinish (cell)
open WhirPowRetries (cycle)
open WhirNonceOverlap (test)
open WhirNoncePosterior (chance)
open WhirNonceSparse (touched member)
open WhirSearchSurvival (avoid reset untouched)
open WhirNonceReuse (branch)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (l r : Trace) (i : ℕ)

def kept := Finset.range i \ touched b s r i

def relaxed := avoid (test b (cycle s)) (kept b s r i) ∩
  ((test b (cycle s) i).hit ∩ cell l)

def survival := ∏ j ∈ touched b s r i, (1 - chance b s l j)

def essential := seen l ∪ (test b (cycle s) i).coords

theorem subset : branch b s l i ⊆ relaxed b s l r i := by
  rintro w ⟨⟨hit,prev⟩,mem⟩
  exact ⟨Set.mem_iInter₂.mpr fun j m =>
    prev j (Finset.mem_range.mp (Finset.mem_sdiff.mp m).1),hit,mem⟩

theorem factor (hi : i < 2^64) :
    law (branch b s l i) = survival b s l r i * law (relaxed b s l r i) := by
  have sub : touched b s r i ⊆ Finset.range i :=
    fun _ h => Finset.mem_range.mpr ((member b s r hi).mp h).1
  unfold branch WhirNonceRisk.win relaxed survival
  rw [WhirNoncePosterior.exact _ _ _ hi,WhirNoncePosterior.product b s l hi (kept b s r i)
    (fun _ m => Finset.mem_range.mp (Finset.mem_sdiff.mp m).1),
    WhirNoncePosterior.likelihood,← Finset.prod_sdiff sub,kept]
  ac_rfl

theorem invariant (hi : i < 2^64) :
    OraclePosterior.override (seen r \ essential b s l i) (fun _ => 0) ⁻¹'
      relaxed b s l r i = relaxed b s l r i := by
  let t : WhirAdaptiveSearch.Test := ⟨seen r \ essential b s l i,fun _ => ∅⟩
  have dis (j) (m : j ∈ kept b s r i) : Disjoint t.coords (test b (cycle s) j).coords := by
    obtain ⟨a,h⟩ := Finset.mem_sdiff.mp m
    have d : Disjoint (test b (cycle s) j).coords (seen r) :=
      by_contra fun bad => h ((member b s r hi).mpr ⟨Finset.mem_range.mp a,bad⟩)
    exact Disjoint.mono_left Finset.sdiff_subset d.symm
  have di : Disjoint t.coords (test b (cycle s) i).coords :=
    Disjoint.mono_right Finset.subset_union_right Finset.sdiff_disjoint
  have dl : reset t ⁻¹' cell l = cell l := by
    rw [← WhirAdaptiveSearch.residual_hit]
    exact untouched _ _ (Disjoint.mono_right Finset.subset_union_left Finset.sdiff_disjoint)
  change reset t ⁻¹' _ = _
  rw [relaxed,Set.preimage_inter,WhirSearchSurvival.stable _ _ _ dis,
    Set.preimage_inter,untouched _ _ di,dl]

theorem bound (hi : i < 2^64) (k : ℕ) (d : ENNReal)
    (shared : (seen r ∩ essential b s l i).card ≤ k)
    (loss : (256 : ENNReal)^k ≤ survival b s l r i * d) :
    law (branch b s l i ∩ cell r) ≤ law (branch b s l i) * d * law (cell r) := by
  have me : MeasurableSet (relaxed b s l r i) :=
    (WhirSearchSurvival.avoid_measurable _ _).inter
      ((WhirSearchSurvival.measurable _).inter (assignment_measurable _ _))
  have le : law (relaxed b s l r i) * 256^k ≤ law (branch b s l i) * d := by
    rw [factor b s l r i hi,mul_comm (survival b s l r i),mul_assoc]
    exact mul_le_mul_right loss _
  refine (measure_mono (Set.inter_subset_inter (subset b s l r i) (Set.Subset.refl (cell r)))).trans ?_
  refine (WhirNonceReuse.local_mass _ me _ _ k (invariant b s l r i hi) (fun _ => shared)).trans ?_
  exact mul_le_mul_left le _

theorem union_bound (u : Finset ℕ) (p : ℕ → ENNReal) :
    1 ≤ (∑ j ∈ u, p j) + ∏ j ∈ u, (1 - p j) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    let x := ∏ k ∈ u, (1 - p k)
    have le : x ≤ 1 := Finset.prod_le_one (fun _ _ => tsub_le_self)
    have step : x ≤ p j + (1 - p j) * x := by
      calc
        x = 1 * x := (one_mul _).symm
        _ ≤ (p j + (1 - p j)) * x := mul_le_mul_left (by rw [add_comm]; exact le_tsub_add) _
        _ ≤ _ := by rw [add_mul]; exact add_le_add (mul_le_of_le_one_right zero_le le) le_rfl
    rw [Finset.sum_insert hj,Finset.prod_insert hj,add_comm (p j),add_assoc]
    exact ih.trans (add_le_add le_rfl step)

theorem half (small : (∑ j ∈ touched b s r i, chance b s l j) ≤ 1 / 2) :
    1 ≤ survival b s l r i * 2 := by
  have h : 1 ≤ 1 / 2 + survival b s l r i :=
    (union_bound _ _).trans (add_le_add small le_rfl)
  have le : (1 : ENNReal) / 2 ≤ survival b s l r i := by
    apply (ENNReal.add_le_add_iff_left (by finiteness : (1 : ENNReal) / 2 ≠ ⊤)).mp
    rw [ENNReal.add_halves]
    exact h
  rw [mul_two]
  exact h.trans (add_le_add le le_rfl)

def live := (touched b s r i).filter fun j => ¬ WhirNonceOverlap.rejects b (cycle s) l j

theorem counted (grind : b = 17 ∨ b = 18)
    (free : ∀ j ∈ live b s l r i, Disjoint (test b (cycle s) j).coords (seen l))
    (count : (live b s l r i).card ≤ 2^(b-1)) :
    1 ≤ survival b s l r i * 2 := by
  apply half
  have eq : ∑ j ∈ touched b s r i, chance b s l j =
      ∑ j ∈ live b s l r i, chance b s l j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j m h
    have bad : WhirNonceOverlap.rejects b (cycle s) l j :=
      by_contra fun n => h (Finset.mem_filter.mpr ⟨m,n⟩)
    rw [chance,ite_eq_left bad]
  rw [eq,Finset.sum_congr rfl (fun j m => WhirNonceSparse.free b s l grind (free j m)),
    Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_left (Nat.cast_le.mpr count) _).trans ?_
  rcases grind with rfl|rfl <;>
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;> norm_num

end
end FormalProof4FHE.HasteBoots.WhirNonceDiscount
