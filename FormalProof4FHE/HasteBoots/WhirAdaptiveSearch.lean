module
public import FormalProof4FHE.HasteBoots.WhirSelectionProfile

@[expose] public section
/-! Charge a reachable test once on each path that touches its bytes
or nominates it at the end. The selector may reuse the shared tape. -/
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveSearch
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirSharedMachine (shared view)
open WhirLogSelection (Trace Case seen chosen record fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open OracleProgram (Program run)
open WhirSelectionBits (Options box weight split_mass box_mass)
open scoped Classical
noncomputable section

structure Test where
  coords : Finset Coordinate
  allowed : Options

def Test.hit (t : Test) := box t.coords t.allowed

variable {A K : Type} (p : Program A) (targets : A → Finset K) (test : K → Test)

def reachable := (logs (record p)).biUnion fun l => targets (chosen p l)

def relevant (l : Trace) (k : K) :=
  k ∈ targets (chosen p l) ∨ ¬ Disjoint (seen l) (test k).coords

def charged (l : Trace) := (reachable p targets).filter (relevant p targets test l)

def success : Set World :=
  {w | ∃ k ∈ targets (run p (shared w)).run.1, w ∈ (test k).hit}

theorem partition (e : Set World) :
    law e = ∑ l ∈ logs (record p), law (cell l ∩ e) := by
  have h := WhirLogSelection.partition p (law.restrict e)
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => Measure.restrict_apply (assignment_measurable _ _)

/-- On the omitted paths the selector never reads a test coordinate.
Subtract their independent mass from the full partition. -/
theorem charge_mass (k : K) :
    ∑ l ∈ logs (record p) with relevant p targets test l k, law (cell l ∩ (test k).hit) =
    ∑ l ∈ logs (record p) with relevant p targets test l k, law (cell l) * law (test k).hit := by
  let s := logs (record p)
  let f := fun l => relevant p targets test l k
  let g := fun l => law (cell l ∩ (test k).hit)
  let h := fun l => law (cell l) * law (test k).hit
  have total : ∑ l ∈ s, g l = ∑ l ∈ s, h l := by
    unfold g h s
    rw [← partition,← Finset.sum_mul,← WhirLogSelection.partition,measure_univ,one_mul]
  have skipped : ∑ l ∈ s with ¬ f l, g l = ∑ l ∈ s with ¬ f l, h l := by
    apply Finset.sum_congr rfl
    intro l hl
    have dis : Disjoint (seen l) (test k).coords := by
      exact Classical.byContradiction fun nd => (Finset.mem_filter.mp hl).2 (.inr nd)
    unfold g h Test.hit
    rw [box_mass]
    exact split_mass _ _ _ _ dis
  have fin : ∑ l ∈ s with ¬ f l, g l ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_ne_top law (test k).hit)
    rw [partition p]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change ∑ l ∈ s with f l, g l = ∑ l ∈ s with f l, h l
  apply (ENNReal.add_left_inj fin).mp
  rw [Finset.sum_filter_add_sum_filter_not,skipped,Finset.sum_filter_add_sum_filter_not]
  exact total

theorem risk :
    law (success p targets test) ≤ ∑ l ∈ logs (record p),
      law (cell l) * ∑ k ∈ charged p targets test l, law (test k).hit := by
  rw [partition p]
  refine le_trans (b := ∑ l ∈ logs (record p),
    ∑ k ∈ charged p targets test l, law (cell l ∩ (test k).hit)) ?_ ?_
  · apply Finset.sum_le_sum
    intro l hl
    refine le_trans (measure_mono ?_) (measure_biUnion_finset_le _
      (fun k => cell l ∩ (test k).hit))
    rintro w ⟨hw,k,hk,hit⟩
    rw [fixed p l hl w hw] at hk
    have m : k ∈ charged p targets test l :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨l,hl,hk⟩,.inl hk⟩
    exact Set.mem_iUnion₂.mpr ⟨k,m,hw,hit⟩
  · apply le_of_eq
    simp only [charged,Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter,← Finset.sum_filter]
    exact charge_mass p targets test k

def residualTest (r : Trace) : Test := ⟨seen r, fun c => {tape r c}⟩

theorem residual_hit (r : Trace) : (residualTest r).hit = cell r := by
  ext w
  change (∀ c ∈ seen r, w c ∈ ({tape r c} : Finset Byte)) ↔ ∀ c ∈ seen r, w c = tape r c
  simp

variable (pick : Program Case)

def extra (l : Trace) := (reachable pick Case.residual).filter fun r =>
  r ∉ (chosen pick l).residual ∧ ¬Disjoint (seen l) (seen r)

theorem guarded :
    law (WhirLogSelection.failure pick) ≤ 1 / 2^80 +
      ∑ l ∈ logs (record pick), law (cell l) * ∑ r ∈ extra pick l, law (cell r) := by
  have eq : WhirLogSelection.failure pick = success pick Case.residual residualTest := by
    ext w
    simp only [WhirLogSelection.failure,success,Set.mem_ofPred_eq,residual_hit,
      WhirSelectionBias.covered_iff]
  rw [eq]
  refine (risk pick Case.residual residualTest).trans ?_
  have total : ∑ l ∈ logs (record pick), law (cell l) * (1 / 2^80) = 1 / 2^80 := by
    rw [← Finset.sum_mul,← WhirLogSelection.partition,measure_univ,one_mul]
  conv_rhs => lhs; rw [← total]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le)
  simp only [residual_hit]
  let c := chosen pick l
  have sub : charged pick Case.residual residualTest l ⊆ c.residual ∪ extra pick l := by
    intro r hr
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hr
    by_cases a : r ∈ c.residual
    · exact Finset.mem_union_left _ a
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,a,h.resolve_left a⟩)
  refine (Finset.sum_le_sum_of_subset sub).trans ?_
  have dis : Disjoint c.residual (extra pick l) :=
    Finset.disjoint_left.mpr fun _ hr he => (Finset.mem_filter.mp he).2.1 hr
  rw [Finset.sum_union dis,← c.mass]
  exact add_le_add_left c.risk _

theorem budget (q : ℕ) (rate : ENNReal)
    (cost : ∀ l ∈ logs (record p), (charged p targets test l).card ≤ q)
    (bound : ∀ k, law (test k).hit ≤ rate) :
    law (success p targets test) ≤ q * rate := by
  refine (risk p targets test).trans ?_
  have total : ∑ l ∈ logs (record p), law (cell l) * (q * rate) = q * rate := by
    rw [← Finset.sum_mul,← WhirLogSelection.partition,measure_univ,one_mul]
  refine le_trans ?_ total.le
  apply Finset.sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left _ (zero_le)
  refine (Finset.sum_le_sum (s := charged p targets test l) (fun k _ => bound k)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cost l hl) (zero_le)

theorem no_extra (covered : ∀ l ∈ logs (record pick), ∀ r ∈ reachable pick Case.residual,
    ¬Disjoint (seen l) (seen r) → r ∈ (chosen pick l).residual) :
    law (WhirLogSelection.failure pick) ≤ 1 / 2^80 := by
  have empty (l) (hl : l ∈ logs (record pick)) : extra pick l = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨m,a,b⟩ := Finset.mem_filter.mp hr
    exact a (covered l hl r m b)
  refine (guarded pick).trans ?_
  rw [Finset.sum_eq_zero (fun l hl => by rw [empty l hl,Finset.sum_empty,mul_zero]),add_zero]

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveSearch
