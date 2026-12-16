module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarRelease
import all FormalProof4FHE.HasteBoots.WhirHonestWireReady
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveEntry

@[expose] public section
/-! Recover the actual sampler run from the recorded tape without a fuel bound. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFallbackTape
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGroundQueries (answer)
open WhirHonestQueryState (State collectState finish)
open WhirHonestQueryPhases (record read)
open WhirHonestQuerySchedule (Job plan fixed program)
open WhirHonestFixedSampling (commands)
open WhirHonestStageRegistry (Ready)
open WhirHonestWireCollector (Framed first)
open WhirHonestReaderTape (recorded)
open WhirRootRegistration (root packets)
open WhirAuxFork (Parent)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestWireEntry (heads)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

open WhirHonestWireReady (Sampled fromRecord report)
open WhirHonestPackageRun (sample)
open WhirSharedMachine (shared)

private theorem live (x : InputPlan u)
    (ok : Ready u.base.d u.base.fuel u.aux (recorded u x w) x) :
    Ready u.base.d u.base.fuel u.aux w x := by
  obtain ⟨obs,run⟩ := (WhirHonestStageRegistry.exact_entry _ _ _ _ x).mpr ok
  have truth := (OracleProgram.run_replay (sample u x)).truthful (shared w)
  unfold Ready
  rw [← WhirHonestPackageSampler.success]
  exact ⟨_,obs,((OracleProgram.run_replay (sample u x)).replay _ _
    (WhirPreludeCases.truthful truth)).symm.trans run⟩

private theorem pair (z : Job u × World) (j : Job u)
    (eq : z = (j,recorded (fixed u j) (plan u j) w)) :
    Ready u.base.d u.base.fuel u.aux z.2 (plan u z.1) → Sampled u w z := by
  subst z
  intro ok
  exact ⟨live (fixed u j) w (plan u j) ok,rfl⟩

def Live (pre : OracleProgram.Program State) :=
  ∀ v, let z := read u recipes space fields (answer pre v).1
       Ready u.base.d u.base.fuel u.aux z.2 (plan u z.1) → Sampled u v z

theorem sampled : Live u recipes space fields (collectState u recipes space aux l fields) := by
  intro w
  have eq : answer (program u recipes space aux l fields) w =
      read u recipes space fields (answer (record u recipes space aux l fields) w) :=
    fromRecord w _ _ _ (WhirHonestQueryPhases.exact_schedule u recipes space aux l fields)
  unfold collectState
  rw [first,← eq]
  exact pair u w _ (WhirHonestQuerySchedule.chosen u recipes space aux l fields w)
    (report u recipes space aux l fields w).1

theorem seed (st : State) :
    (read u recipes space fields st.1).1.seed = recipes (st.1.1 0) := by
  let a := WhirHonestQueryPhases.task u recipes fields st.1.1
  let out := WhirHonestPhaseReplay.replay (WhirHonestJointHistory.produce u.base.d u.base.fuel a) st.1.2.1
  exact WhirHonestAdaptiveEntry.seed u recipes space a out

def First (pre : OracleProgram.Program State) (p : OracleProgram.Program Roots) :=
  ∀ v, (answer pre v).1.1 = answer p v

theorem roots : First (collectState u recipes space aux l fields)
    (WhirHonestQueryPhases.initial u recipes aux l) := by
  intro w
  unfold collectState record
  rw [first,first]

end
end FormalProof4FHE.HasteBoots.WhirHonestFallbackTape
