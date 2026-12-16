module
public import FormalProof4FHE.HasteBoots.WhirHonestInstalledTape
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot
import all FormalProof4FHE.HasteBoots.WhirHonestWireReady

@[expose] public section
/-! Recover the selected job and its key independently of the producer outcome. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstalledJob
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGroundQueries (answer)
open WhirHonestQueryPhases (record read initial)
open WhirHonestQuerySchedule (Job fixed plan program)
open WhirHonestQuerySampling (selected)
open WhirHonestReaderTape (recorded)
open WhirHonestRegistryReplay (key)
open WhirHonestWireReady (report fromRecord)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

def chosen (j : Job u) := (j,recorded (fixed u j) (plan u j) w)

private theorem pair (p : OracleProgram.Program (Job u × World)) (j : Job u)
    (eq : WhirHonestAdaptivePlan.value p w =
      (j,WhirPreludeCases.tape (OracleProgram.run (WhirHonestQuerySchedule.stage u j)
        (WhirSharedMachine.shared w)).run.2)) : answer p w = chosen u w j := eq

theorem job : read u recipes space fields (answer (record u recipes space aux l fields) w) =
    chosen u w (selected u recipes space aux l fields w) := by
  have eq : answer (program u recipes space aux l fields) w =
      read u recipes space fields (answer (record u recipes space aux l fields) w) :=
    fromRecord w _ _ _ (WhirHonestQueryPhases.exact_schedule u recipes space aux l fields)
  rw [← eq]
  exact pair u w _ (WhirHonestQuerySchedule.chosen u recipes space aux l fields w) (report u recipes space aux l fields w).1

private theorem first (t : WhirHonestQueryPhases.Prefix) :
    (read u recipes space fields t).1.key = t.1 0 := by
  let a := WhirHonestQueryPhases.task u recipes fields t.1
  suffices ∀ o, (WhirHonestQuerySchedule.build u recipes space a o).key = a.roots 0 from this _
  intro o
  cases o with
  | none => rfl
  | some x => unfold WhirHonestQuerySchedule.build; dsimp only; split <;> rfl

open WhirHonestQueryPhases (Prefix)
open OracleProgram (Program)

def RootAt (p : Program Prefix) (r : Digest) := (answer p w).1 0 = r

private theorem identify (p : Program Prefix) (j : Job u)
    (eq : read u recipes space fields (answer p w) = chosen u w j) (r : Digest) (hr : RootAt w p r) :
    j.key = r := by
  have h := first u recipes space fields (answer p w)
  rw [eq] at h
  exact h.trans hr

private theorem projection (p : OracleProgram.Program Roots)
    (f : Roots → OracleProgram.Program (WhirHonestPhaseReplay.Log × WhirHonestPhaseReplay.Log))
    (r : Digest) (start : answer p w 0 = r) :
    RootAt w (WhirHonestPhaseReplay.collect p f) r := by
  unfold RootAt
  rw [WhirHonestWireCollector.first]
  exact start

private theorem initialKey :
    answer (initial u recipes aux l) w 0 = key aux l u w := by
  unfold initial WhirHonestRootSchedule.pick
  exact WhirHonestAdaptiveRoot.firstDigest l w _ _ _

private theorem root :
    RootAt w (record u recipes space aux l fields) (key aux l u w) := by
  unfold record
  exact projection w (initial u recipes aux l) _ (key aux l u w) (initialKey u recipes aux l w)

theorem digest : (selected u recipes space aux l fields w).key = key aux l u w :=
  identify u recipes space fields w (record u recipes space aux l fields)
    (selected u recipes space aux l fields w) (job u recipes space aux l fields w)
    (key aux l u w) (root u recipes space aux l fields w)

end
end FormalProof4FHE.HasteBoots.WhirHonestInstalledJob
