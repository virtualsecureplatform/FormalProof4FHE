module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitAudit
import all FormalProof4FHE.HasteBoots.WhirHonestStreamEightyMachine

@[expose] public section
/-! Bound the first submission at any finite stopping time on the shared tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitMachine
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


open WhirHonestStreamSplitProgram (eligible ordinary retained automatic)
open WhirHonestStreamSplitMass (overlap)
open WhirHonestStreamEightyPublic (correct)
open WhirLifetimeSearch (path)
open WhirHonestStreamEightyMachine (stable)

variable (keep : Input → Prop) (k : ℕ)

def stopped (n : ℕ) : Set World := {w |
  eligible keep (path (take step n start) w) ∧
  ∃ x, value (take step n start) w = .inr x ∧
  overlap keep (path (take step n start) w) (path (verify s a l f i x) w) ≤ k ∧
  value (verify s a l f i x) w ≠ none}

private theorem increasing : Monotone (stopped step start s a l f i keep k) := by
  rintro n m le w ⟨ok,x,done,cap,hit⟩
  have same := stable step start n m le w x done
  refine ⟨?_,x,(congrArg Prod.fst same).trans done,?_,hit⟩
  · unfold path
    rw [same]
    exact ok
  · unfold path
    rw [same]
    exact cap

theorem sound (bad : ¬ correct s) :
    law (⋃ n, stopped step start s a l f i keep k n) ≤ 256^k * (1 / 2^80) := by
  rw [(increasing step start s a l f i keep k).measure_iUnion]
  apply iSup_le
  intro n
  by_cases h : Nonempty X
  · let extend : S ⊕ X → X := Sum.elim (fun _ => Classical.choice h) id
    refine (measure_mono ?_).trans (WhirHonestStreamSplitAudit.falseAcceptance
      (take step n start) s a l (f ∘ extend) (i ∘ extend) bad keep k)
    rintro w ⟨ok,x,done,cap,hit⟩
    refine ⟨ok,?_,?_⟩
    · rw [WhirHonestStreamSplitAudit.count,done]
      exact cap
    · rw [submit,result,done]
      exact hit
  refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
  rintro w ⟨_,x,_⟩
  exact (h ⟨x⟩).elim

def fresh : Set World := {w | ∃ n,
  ((path (take step n start) w).filter (retained ordinary)).length ≤ 2^42 ∧
  ∃ x, value (take step n start) w = .inr x ∧
  overlap ordinary (path (take step n start) w) (path (verify s a l f i x) w) = 0 ∧
  value (verify s a l f i x) w ≠ none}

theorem eighty (bad : ¬ correct s) : law (fresh step start s a l f i) ≤ 1 / 2^80 := by
  have h := sound step start s a l f i ordinary 0 bad
  rw [pow_zero,one_mul] at h
  refine (measure_mono ?_).trans h
  rintro w ⟨n,le,x,done,cap,hit⟩
  exact Set.mem_iUnion.mpr ⟨n,automatic _ le,x,done,cap.le,hit⟩

/-- The private tape may select the machine, initial state and the two decision rules. -/
theorem randomized (bad : ¬ correct s) {T : Type} [Fintype T] (weight : T → ENNReal) (total : ∑ t, weight t = 1)
    (machine : T → S → OracleMachine.Command S X) (init : T → S)
    (headers : T → X → Roots → Fields s.design.c.index s.design.c.k)
    (install : T → X → Bool) :
    ∑ t, weight t * law (fresh (machine t) (init t) s a l (headers t) (install t)) ≤
      1 / 2^80 := by
  refine (Finset.sum_le_sum (fun t _ => mul_le_mul' (le_refl (weight t))
    (eighty (machine t) (init t) s a l (headers t) (install t) bad))).trans ?_
  rw [← Finset.sum_mul,total,one_mul]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitMachine
