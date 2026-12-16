module
import all FormalProof4FHE.HasteBoots.WhirHonestOuterCost
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySchedule
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling
public import FormalProof4FHE.HasteBoots.WhirHonestWireCollector
public import FormalProof4FHE.HasteBoots.WhirHonestWireEntry

@[expose] public section
/-! Charge stage fallback on the observed prefix, without requiring
successful lookup generation or enumerating possible jobs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireReady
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

def Sampled (z : Job u × World) :=
  Ready u.base.d u.base.fuel u.aux w (plan u z.1) ∧ z.2 = recorded (fixed u z.1) (plan u z.1) w

def bad := WhirHonestStageHistory.bad OracleProgramMachine.step
  (program u recipes space aux l fields) u.base.d u.base.fuel (commands l u)

theorem bound : law (bad u recipes space aux l fields) ≤
    (commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel :=
  WhirHonestStageHistory.bound _ _ _ _ _

private theorem fromRecord {A B : Type} (p : OracleProgram.Program A) (r : OracleProgram.Program B)
    (f : B → A) (h : WhirHonestPhaseReplay.Records p r f) :
    answer p w = f (answer r w) := congrArg Prod.fst (h w)

private theorem recordedPair {A : Type} (prog : OracleProgram.Program (Job u × World))
    (j : Job u) (f : OracleProgram.Program A) (cap : ℕ)
    (positive : 0 < u.base.fuel)
    (out : w ∉ WhirHonestStageHistory.bad OracleProgramMachine.step prog u.base.d u.base.fuel cap)
    (log : WhirHonestQuerySchedule.Report w prog j f (WhirHonestQuerySchedule.stage u j) cap) :
    Sampled u w (answer prog w) := by
  have ready := WhirHonestStageHistory.ready OracleProgramMachine.step
    prog u.base.d u.base.fuel cap
    u.aux (plan u j) positive out log.2.2.2
  change Sampled u w (WhirHonestAdaptivePlan.value prog w)
  rw [log.1]
  exact ⟨ready,rfl⟩

open WhirHonestQuerySchedule (task stage chosen build facts producerCost stageCost)
open WhirHonestJointHistory (produce)

theorem report :
    let v := task u recipes aux l fields w
    let j := chosen u recipes space aux l fields w
    WhirHonestQuerySchedule.Report w (program u recipes space aux l fields) j
      (produce u.base.d u.base.fuel v) (stage u j) (commands l u) := by
  have h := facts w (WhirHonestAdaptivePlan.pick aux l u recipes fields)
    (produce u.base.d u.base.fuel) (build u recipes space)
    (D := fun y => Option (WhirHonestPackageRun.Output (fixed u y)))
    (stage u) (WhirHonestFourRoots.budget l)
    (WhirHonestProducerCost.budget u.base.fuel 1 u.base.br u.base.ks)
    ((u.base.rl+u.base.rr+8)*(u.base.fuel+3))
    (WhirHonestOuterCost.picked l w u recipes aux fields) (producerCost u w) (stageCost u w)
  exact WhirHonestQuerySampling.exposeReport w _ _ _ _ _ _ _ h
    (program u recipes space aux l fields) (task u recipes aux l fields w)
    (chosen u recipes space aux l fields w) (commands l u) rfl rfl rfl rfl

theorem anyLayout (positive : 0 < u.base.fuel)
    (out : w ∉ bad u recipes space aux l fields) :
    Sampled u w (read u recipes space fields (answer (collectState u recipes space aux l fields) w).1) := by
  have eq : answer (program u recipes space aux l fields) w =
      read u recipes space fields (answer (record u recipes space aux l fields) w) :=
    fromRecord w _ _ _ (WhirHonestQueryPhases.exact_schedule u recipes space aux l fields)
  unfold collectState
  rw [first,← eq]
  exact recordedPair u w _ _ _ _ positive out (report u recipes space aux l fields w)

theorem selected (_only : FirstOnly l) (positive : 0 < u.base.fuel)
    (out : w ∉ bad u recipes space aux l fields) :
    Sampled u w (read u recipes space fields (answer (collectState u recipes space aux l fields) w).1) := by
  exact anyLayout u recipes space aux l fields w positive out

theorem key (st : State) : (read u recipes space fields st.1).1.key = st.1.1 0 := by
  let a := WhirHonestQueryPhases.task u recipes fields st.1.1
  suffices ∀ o, (WhirHonestQuerySchedule.build u recipes space a o).key = a.roots 0 from this _
  intro o
  cases o with
  | none => rfl
  | some x => unfold WhirHonestQuerySchedule.build; dsimp only; split <;> rfl

def Headers (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (a : Parent) :=
  let h := heads (packets (compiled (finish u z rs)).reg a)
  h.1.head? = some 0 ∧ h.2.head? = some 0

theorem framed (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (a : Parent) (same : root a = z.1.key) (ready : Sampled u w z)
    (head : Headers u z rs a) : Framed u z.1 := by
  obtain ⟨j,t⟩ := z
  obtain ⟨ok,eq⟩ := ready
  change t = recorded (fixed u j) (plan u j) w at eq
  subst t
  unfold Headers at head
  rw [WhirHonestWireEntry.selected u w rs a j same ok] at head
  exact head

end
end FormalProof4FHE.HasteBoots.WhirHonestWireReady
