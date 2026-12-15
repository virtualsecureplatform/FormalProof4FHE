module
public import FormalProof4FHE.HasteBoots.WhirNonceBudget

@[expose] public section
/-! Combine the log of an adaptive seed computation and the accepting
verifier log on one tape. Shared bytes must agree and are counted once. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceJoin
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirLogSelection (Trace Case seen)
open WhirPreludeCases (logs tape filled)
open WhirAuxFinish (cell cell_eq)
open WhirCertificateInterval (compatible weight)
open WhirSharedMachine (shared view)
open WhirJointQueries (Seed)
open WhirNonceRisk (win)
open WhirNonceSparse (score)
open WhirCompactSelection (event)
open WhirForcedLifetime (joint)
open scoped Classical
noncomputable section

theorem union (l r : Trace) : seen (l ++ r) = seen l ∪ seen r := by
  simp only [seen,List.map_append,footprint,List.toFinset_append,Finset.union_biUnion]

variable {A B : Type} {p : WhirForkExecution.Check A} {v : WhirForkExecution.Check B}
    {l r : Trace}

theorem agrees (hl : l ∈ logs p) {w : World} (hw : w ∈ cell l) :
    Agrees (shared w) l := by
  rw [cell_eq _ _ hl] at hw
  change (OracleProgram.run p (shared w)).run.2 = l at hw
  rw [← hw]
  exact (OracleProgram.run_replay p).truthful _

theorem merge (hl : l ∈ logs p) (hr : r ∈ logs v) (ok : compatible l r) :
    cell l ∩ cell r = cell (l ++ r) := by
  let u := WhirSelectionBias.force r (tape l)
  have a : u ∈ cell l := (WhirReplayPool.matched _ _ _).mpr ⟨ok,fun _ _ => rfl⟩
  have d : u ∈ cell r := WhirSelectionBias.force_mem _ _
  have h : Agrees (shared u) (l ++ r) :=
    (agrees_append _ _ _).mpr ⟨agrees hl a,agrees hr d⟩
  have fix := filled (WhirScalarEvidence.mapped _ h)
  ext w
  constructor
  · rintro ⟨m,n⟩ x hx
    rw [fix x hx]
    change x ∈ seen (l ++ r) at hx
    rw [union] at hx
    rcases Finset.mem_union.mp hx with e|e
    · exact (m x e).trans (a x e).symm
    · exact (n x e).trans (d x e).symm
  · intro m
    have same (x) (hx : x ∈ seen l ∪ seen r) : w x = u x := by
      rw [← union] at hx
      exact (m x hx).trans (fix x hx)
    exact ⟨fun x hx => (same x (Finset.mem_union_left _ hx)).trans (a x hx),
      fun x hx => (same x (Finset.mem_union_right _ hx)).trans (d x hx)⟩

variable (b : ℕ) (s : Seed)

theorem pair (grind : b = 17 ∨ b = 18) {i : ℕ} (hi : i < 2^64)
    (hl : l ∈ logs p) (hr : r ∈ logs v) :
    law (win b s i ∩ (cell l ∩ cell r)) = score b s (l ++ r) i * weight l r := by
  rw [← WhirCertificateInterval.pair]
  by_cases ok : compatible l r
  · rw [merge hl hr ok,win,WhirNoncePosterior.exact b s _ hi,
      WhirNonceSparse.exact b s _ grind hi]
  · have empty : cell l ∩ cell r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨m,n⟩
      apply ok
      intro x hx
      obtain ⟨a,d⟩ := Finset.mem_inter.mp hx
      exact (m x a).symm.trans (n x d)
    rw [empty,Set.inter_empty,measure_empty,mul_zero]

def term (l : Trace) (c : Case) (i : ℕ) :=
  ∑ r ∈ joint c, score b s (l ++ r) i * weight l r

theorem branch (grind : b = 17 ∨ b = 18) {i : ℕ} (hi : i < 2^64)
    (hl : l ∈ logs p) (c : Case) :
    law (cell l ∩ (win b s i ∩ event c)) = term b s l c i := by
  have meas : MeasurableSet (win b s i ∩ cell l) :=
    (WhirNonceRisk.measurable b s i).inter (assignment_measurable _ _)
  unfold event term joint
  rw [← Set.inter_assoc,Set.inter_comm (cell l),Set.inter_comm,
    ← Measure.restrict_apply' meas,Case.mass]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Measure.restrict_apply' meas,Set.inter_comm,Set.inter_assoc]
  exact pair b s grind hi hl (Finset.mem_filter.mp hr).1

end
end FormalProof4FHE.HasteBoots.WhirNonceJoin
