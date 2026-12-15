module
public import FormalProof4FHE.HasteBoots.WhirNonceDiscount

@[expose] public section
/-! An alternative estimate that forgets the winning test as well.
On a possible branch, preparation can only increase its pass probability. -/
namespace FormalProof4FHE.HasteBoots.WhirWinnerCost
open WhirNonceDiscount (kept survival)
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

def loose := avoid (test b (cycle s)) (kept b s r i) ∩ cell l

theorem subset : branch b s l i ⊆ loose b s l r i := by
  intro w hw
  have h := WhirNonceDiscount.subset b s l r i hw
  exact ⟨h.1,h.2.2⟩

theorem passing (grind : b = 17 ∨ b = 18) (possible : (branch b s l i).Nonempty) :
    1 / 2^b ≤ chance b s l i := by
  obtain ⟨w,h,m⟩ := possible
  have good := ((WhirNoncePosterior.compatible b s l i m).mp h.1).1
  rw [chance,ite_eq_right good,← WhirSelectionBits.box_mass,
    ← WhirSearchWork.exact_rate b grind (cycle s i)]
  exact measure_mono fun _ hw x hx => hw x (Finset.mem_sdiff.mp hx).1

theorem factor (hi : i < 2^64) :
    law (branch b s l i) = survival b s l r i * chance b s l i * law (loose b s l r i) := by
  rw [WhirNonceDiscount.factor b s l r i hi,WhirNonceDiscount.relaxed,
    WhirNoncePosterior.product b s l hi (kept b s r i)
      (fun _ m => Finset.mem_range.mp (Finset.mem_sdiff.mp m).1),
    loose,WhirNonceSurvival.product b s l (kept b s r i)
      (fun _ m => (Finset.mem_range.mp (Finset.mem_sdiff.mp m).1).trans hi)]
  ac_rfl

theorem invariant (hi : i < 2^64) :
    OraclePosterior.override (seen r \ seen l) (fun _ => 0) ⁻¹'
      loose b s l r i = loose b s l r i := by
  let t : WhirAdaptiveSearch.Test := ⟨seen r \ seen l,fun _ => ∅⟩
  have dis (j) (m : j ∈ kept b s r i) : Disjoint t.coords (test b (cycle s) j).coords := by
    obtain ⟨a,h⟩ := Finset.mem_sdiff.mp m
    have d : Disjoint (test b (cycle s) j).coords (seen r) :=
      by_contra fun bad => h ((member b s r hi).mpr ⟨Finset.mem_range.mp a,bad⟩)
    exact Disjoint.mono_left Finset.sdiff_subset d.symm
  have dl : reset t ⁻¹' cell l = cell l := by
    rw [← WhirAdaptiveSearch.residual_hit]
    exact untouched _ _ Finset.sdiff_disjoint
  change reset t ⁻¹' _ = _
  rw [loose,Set.preimage_inter,WhirSearchSurvival.stable _ _ _ dis,dl]

theorem bound (hi : i < 2^64) (grind : b = 17 ∨ b = 18)
    (possible : (branch b s l i).Nonempty) (d : ENNReal)
    (loss : (256 : ENNReal)^(seen r ∩ seen l).card * 2^b ≤ survival b s l r i * d) :
    law (branch b s l i ∩ cell r) ≤ law (branch b s l i) * d * law (cell r) := by
  have me : MeasurableSet (loose b s l r i) :=
    (WhirSearchSurvival.avoid_measurable _ _).inter (assignment_measurable _ _)
  have le : law (loose b s l r i) * 256^(seen r ∩ seen l).card ≤ law (branch b s l i) * d := by
    have h := (mul_le_mul_left loss _).trans (mul_le_mul_right (passing b s l i grind possible) _)
    rw [mul_assoc,ENNReal.mul_div_cancel (by positivity) (by finiteness),mul_one] at h
    rw [factor b s l r i hi]
    exact (mul_le_mul_right h _).trans_eq (by ac_rfl)
  refine (measure_mono (Set.inter_subset_inter (subset b s l r i) (Set.Subset.refl (cell r)))).trans ?_
  refine (WhirNonceReuse.local_mass _ me _ _ _ (invariant b s l r i hi) (fun _ => le_rfl)).trans ?_
  exact mul_le_mul_left le _

end
end FormalProof4FHE.HasteBoots.WhirWinnerCost
