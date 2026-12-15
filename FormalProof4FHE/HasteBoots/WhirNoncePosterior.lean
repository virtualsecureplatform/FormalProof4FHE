module
public import FormalProof4FHE.HasteBoots.WhirNonceWindow

@[expose] public section
/-! Exact first-hit likelihood on a verifier log. The winning digest
and any number of earlier digests may have been partially or fully read. -/
namespace FormalProof4FHE.HasteBoots.WhirNoncePosterior
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace seen)
open WhirAuxFinish (cell)
open WhirJointQueries (Seed)
open WhirPowRetries (cycle)
open WhirNonceOverlap (test rejects)
open WhirAdaptiveSearch (Test residualTest residual_hit)
open WhirSearchSurvival (avoid reset untouched measurable)
open WhirNonceSelector (first)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (r : Trace)

def rest (j : ℕ) : Test :=
  ⟨(test b (cycle s) j).coords \ seen r,(test b (cycle s) j).allowed⟩

def chance (j : ℕ) : ENNReal :=
  if rejects b (cycle s) r j then 0 else
    WhirSelectionBits.weight (rest b s r j).coords (rest b s r j).allowed

theorem compatible (j : ℕ) {w : World} (hw : w ∈ cell r) :
    w ∈ (test b (cycle s) j).hit ↔
      ¬ rejects b (cycle s) r j ∧ w ∈ (rest b s r j).hit := by
  constructor
  · intro h
    refine ⟨?_,fun x hx => h x (Finset.mem_sdiff.mp hx).1⟩
    rintro ⟨x,m,no⟩
    obtain ⟨a,d⟩ := Finset.mem_inter.mp m
    exact no ((hw x d) ▸ h x a)
  · rintro ⟨ok,h⟩ x hx
    by_cases m : x ∈ seen r
    · rw [hw x m]
      exact by_contra fun bad => ok ⟨x,Finset.mem_inter.mpr ⟨hx,m⟩,bad⟩
    exact h x (Finset.mem_sdiff.mpr ⟨hx,m⟩)

theorem winning (j : ℕ) :
    law ((test b (cycle s) j).hit ∩ cell r) = chance b s r j * law (cell r) := by
  unfold chance
  split
  next bad =>
    have eq : (test b (cycle s) j).hit ∩ cell r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun _ h => ((compatible b s r j h.2).mp h.1).1 bad
    rw [eq,measure_empty,zero_mul]
  next ok =>
    have eq : (test b (cycle s) j).hit ∩ cell r = (rest b s r j).hit ∩ cell r := by
      ext w
      simp only [Set.mem_inter_iff]
      exact and_congr_left fun hw => (compatible b s r j hw).trans (and_iff_right ok)
    rw [eq,Set.inter_comm,mul_comm]
    exact WhirSelectionBits.split_mass (seen r) _ _ _ Finset.disjoint_sdiff

theorem losing (j : ℕ) (e : Set World) (me : MeasurableSet e) (sub : e ⊆ cell r)
    (fix : reset (rest b s r j) ⁻¹' e = e) :
    law ((test b (cycle s) j).hitᶜ ∩ e) = (1 - chance b s r j) * law e := by
  unfold chance
  split
  next bad =>
    have inc : e ⊆ (test b (cycle s) j).hitᶜ :=
      fun _ m h => ((compatible b s r j (sub m)).mp h).1 bad
    rw [Set.inter_eq_self_of_subset_right inc,tsub_zero,one_mul]
  next ok =>
    have eq : (test b (cycle s) j).hitᶜ ∩ e = (rest b s r j).hitᶜ ∩ e := by
      ext w
      simp only [Set.mem_inter_iff,Set.mem_compl_iff]
      exact and_congr_left fun hw =>
        not_congr ((compatible b s r j (sub hw)).trans (and_iff_right ok))
    rw [eq,WhirSearchSurvival.independent _ _ me fix,
      prob_compl_eq_one_sub (measurable _),Test.hit,WhirSelectionBits.box_mass]

theorem separate {j k : ℕ} (hj : j < 2^64) (hk : k < 2^64) (ne : j ≠ k) :
    Disjoint (rest b s r j).coords (test b (cycle s) k).coords := by
  apply Disjoint.mono_left (Finset.sdiff_subset)
  apply WhirSearchWork.separate _ (WhirAdaptiveInputs.pow_local _)
  intro h
  exact ne ((WhirNonceBill.decode_cycle s hj).symm.trans
    ((congrArg (WhirNonceBill.decode s) h).trans (WhirNonceBill.decode_cycle s hk)))

theorem product {i : ℕ} (hi : i < 2^64) (u : Finset ℕ) (before : ∀ j ∈ u, j < i) :
    law (avoid (test b (cycle s)) u ∩ ((test b (cycle s) i).hit ∩ cell r)) =
      (∏ j ∈ u, (1 - chance b s r j)) * (chance b s r i * law (cell r)) := by
  induction u using Finset.induction_on with
  | empty => simp [avoid,winning]
  | @insert j u hj ih =>
    have lt := before j (Finset.mem_insert_self _ _)
    have prev (k) (m : k ∈ u) := before k (Finset.mem_insert_of_mem m)
    have split : avoid (test b (cycle s)) (insert j u) =
        (test b (cycle s) j).hitᶜ ∩ avoid (test b (cycle s)) u := by
      ext w
      simp [avoid]
    have fix : reset (rest b s r j) ⁻¹' cell r = cell r := by
      rw [← residual_hit]
      exact untouched _ _ Finset.sdiff_disjoint
    have old := WhirSearchSurvival.stable (test b (cycle s)) (rest b s r j) u
      (fun k m => separate b s r (lt.trans hi) ((prev k m).trans hi) (by rintro rfl; contradiction))
    rw [split,Set.inter_assoc,losing b s r j
      (avoid (test b (cycle s)) u ∩ ((test b (cycle s) i).hit ∩ cell r))
      ((WhirSearchSurvival.avoid_measurable _ _).inter
        ((measurable _).inter (assignment_measurable _ _)))
      (fun _ h => h.2.2) (by rw [Set.preimage_inter,old,Set.preimage_inter,fix,
        untouched _ _ (separate b s r (lt.trans hi) hi lt.ne)]),
      ih prev,Finset.prod_insert hj,mul_assoc]

def likelihood (i : ℕ) :=
  (∏ j ∈ Finset.range i, (1 - chance b s r j)) * chance b s r i

theorem exact {i : ℕ} (hi : i < 2^64) :
    law ({w | first b (cycle s) i w} ∩ cell r) = likelihood b s r i * law (cell r) := by
  have eq : {w | first b (cycle s) i w} =
      avoid (test b (cycle s)) (Finset.range i) ∩ (test b (cycle s) i).hit := by
    ext w
    simp [first,WhirNonceSelector.hit,avoid,test,and_comm]
  rw [eq,Set.inter_assoc,product b s r hi _ (fun _ m => Finset.mem_range.mp m),likelihood,mul_assoc]

end
end FormalProof4FHE.HasteBoots.WhirNoncePosterior
