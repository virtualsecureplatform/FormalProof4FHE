module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEightyGame

@[expose] public section
/-! One shared exception set for all stopping times of a causal preparation machine. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEightyMachine
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open MeasureTheory
open WhirHonestStreamRouting (program)
open WhirHonestStreamVerdict (loss)
open WhirHonestAdaptivePlan (cost)
open WhirHonestNonceScope (Early)
open WhirHonestWireTrees (Good)

variable {X : Type} {S : Type} (step : S → OracleMachine.Command S X) (start : S) (s : Checked) (a : Advice) (l : Layout)
    (f : X → Roots → Fields s.design.c.index s.design.c.k) (i : X → Bool)

open OracleMachine (take resume)
open WhirHonestStreamEightyGame (verify submit permitted)
open WhirHonestStreamEightyScope (clear)
open WhirHonestStreamEighty (valid)
open WhirSharedMachine (shared)
open OracleProgram (run)

private theorem stable (n m : ℕ) (h : n ≤ m) (w : World) (x : X)
    (done : value (take step n start) w = .inr x) :
    (run (take step m start) (shared w)).run = (run (take step n start) (shared w)).run := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [OracleMachine.take_resume,OracleProgram.run_bind,ObservationReplay.run_bind]
  unfold value at done
  rw [done,resume]
  simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact Prod.ext done.symm rfl

/-- The prover may choose when to submit. It can also diverge or decline to submit. -/
def forged : Set World := {w | ∃ n ≤ 2^42,
  clear (take step n start) w ∧ Good w (take step n start) ∧
  ∃ x, value (take step n start) w = .inr x ∧
  ∃ u, value (verify s a l f i x) w = some u ∧ ¬ valid u w}

private theorem fixed (fallback : X) : law (forged step start s a l f i) ≤ 1 / 2^80 := by
  let p := take step (2^42) start
  let extend : S ⊕ X → X := Sum.elim (fun _ => fallback) id
  obtain ⟨e,se,he⟩ := WhirHonestStreamEightyGame.certificate p s a l (f ∘ extend) (i ∘ extend)
  refine (measure_mono ?_).trans se
  rintro w ⟨n,le,ok,good,x,done,u,hit,bad⟩
  have same := stable step start n _ le w x done
  have localOK : permitted p w := by
    refine ⟨?_,?_,OracleMachineExposure.log_length_le step _ start (shared w)⟩
    · unfold clear WhirLifetimeSearch.path p
      rw [same]
      exact ok
    · unfold Good WhirLifetimeSearch.path p
      rw [same]
      exact good
  by_contra out
  apply bad
  apply he w out localOK
  rw [submit,result,show value p w = .inr x from (congrArg Prod.fst same).trans done]
  exact hit


theorem sound : law (forged step start s a l f i) ≤ 1 / 2^80 := by
  by_cases h : Nonempty X
  · exact fixed step start s a l f i (Classical.choice h)
  refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
  rintro w ⟨_,_,_,_,x,_⟩
  exact (h ⟨x⟩).elim

/-- The private tape may select the machine, initial state and the two decision rules. -/
theorem randomized {T : Type} [Fintype T] (weight : T → ENNReal) (total : ∑ t, weight t = 1)
    (machine : T → S → OracleMachine.Command S X) (init : T → S)
    (headers : T → X → Roots → Fields s.design.c.index s.design.c.k)
    (install : T → X → Bool) :
    ∑ t, weight t * law (forged (machine t) (init t) s a l (headers t) (install t)) ≤
      1 / 2^80 := by
  refine (Finset.sum_le_sum (fun t _ => mul_le_mul' (le_refl (weight t))
    (sound (machine t) (init t) s a l (headers t) (install t)))).trans ?_
  rw [← Finset.sum_mul,total,one_mul]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEightyMachine
