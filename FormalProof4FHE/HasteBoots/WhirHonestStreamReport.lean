module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamTruth
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk

@[expose] public section
/-! Restore the semantic statement for the original selected circuit and its returned parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamReport
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestWireIndex (changeFixed changeCase room)
open WhirHonestWidePrice (ceiling)
open WhirHonestScalarRelease (Report)
open WhirHonestWideJoint (Reported)
open WhirHonestStreamTruth (witnessed)
open WhirHonestQueryState (decode State)
open WhirFixedAssignment (compiled)
open WhirGroundQueries (answer)

def selected (w : World) :=
  compiled (decode u recipes space fields (answer (collectState u recipes space aux l fields) w))

open WhirHonestQueryPhases (read)
open WhirHonestQueryState (finish)
open WhirHonestWireRun (selectedRaw)

private theorem job (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (joint : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k)) (w : World)
    (a : WhirAuxFork.Parent) (p : WhirForkVerifier.Wire u.base.k) (o : WhirForkVerifier.Output u.base.k)
    (raw : value (WhirHonestQueryRule.raw u z rs) w = some (a,p,o))
    (out : WhirHonestWireRelease.result u hl hr z rs joint w a p o) :
    witnessed (compiled (finish u z rs)) w :=
  WhirHonestStreamTruth.wire (compiled (finish u z rs)) hl hr joint w a p o raw out

private theorem state (st : State) (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (joint : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k)) (w : World)
    (a : WhirAuxFork.Parent) (p : WhirForkVerifier.Wire u.base.k) (o : WhirForkVerifier.Output u.base.k)
    (raw : value (selectedRaw u recipes space fields st) w = some (a,p,o))
    (out : WhirHonestWireRelease.result u hl hr (read u recipes space fields st.1) st.2 joint w a p o) :
    witnessed (compiled (decode u recipes space fields st)) w :=
  job u _ _ hl hr joint w a p o raw out

theorem extracted (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World)
    (report : Report u recipes space aux l fields hl hr w) :
    witnessed (selected u recipes space aux l fields w) w := by
  obtain ⟨a,p,o,raw,_,output⟩ := report
  exact state u recipes space fields (answer (collectState u recipes space aux l fields) w)
    hl hr _ w a p o raw output

theorem resized (q : ℕ) (w : World) :
    selected (changeFixed q u) recipes (room q u recipes space) aux l fields w =
      changeCase q (selected u recipes space aux l fields w) := by
  have eq := congrArg (fun t => answer t w)
    (WhirHonestWirePrefix.samePrefix q u recipes space aux l fields)
  exact (congrArg (fun t => compiled (decode (changeFixed q u) recipes
    (room q u recipes space) fields t)) eq).trans
      (WhirHonestWireLift.decodedAt q u recipes space fields _)

private theorem pass (st : State) (w : World)
    (ok : value (WhirHonestQueryRule.verify u (read u recipes space fields st.1) st.2) w ≠ none) :
    WhirHonestWireLift.Passed (compiled (decode u recipes space fields st)) w :=
  WhirHonestWireLift.inner u (read u recipes space fields st.1) st.2 w ok

theorem passed (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    WhirHonestWireLift.Passed (selected u recipes space aux l fields w) w := by
  unfold verifier at ok
  split at ok
  · rw [WhirHonestAdaptivePlan.result] at ok
    exact pass u recipes space fields (value (collectState u recipes space aux l fields) w) w ok
  · exact (ok rfl).elim

private theorem lower (c : WhirLogSelection.Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (w : World) (le : c.budget ≤ ceiling) (ok : WhirHonestWireLift.Passed c w)
    (h : witnessed (changeCase ceiling c) w) : witnessed c w :=
  WhirHonestStreamTruth.restore c hl hr w ceiling le ok h

private theorem backJob (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World) (le : u.base.budget ≤ ceiling)
    (ok : WhirHonestWireLift.Passed (compiled (finish u z rs)) w)
    (h : witnessed (changeCase ceiling (compiled (finish u z rs))) w) :
    witnessed (compiled (finish u z rs)) w :=
  lower (compiled (finish u z rs)) hl hr w le ok h

private theorem back (st : State) (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (w : World) (le : u.base.budget ≤ ceiling)
    (ok : WhirHonestWireLift.Passed (compiled (decode u recipes space fields st)) w)
    (h : witnessed (changeCase ceiling (compiled (decode u recipes space fields st))) w) :
    witnessed (compiled (decode u recipes space fields st)) w :=
  backJob u (read u recipes space fields st.1) st.2 hl hr w le ok h

theorem original (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none)
    (rep : Reported u recipes space aux l fields w) :
    witnessed (selected u recipes space aux l fields w) w := by
  obtain ⟨hl,hr,report⟩ := rep
  have h := extracted (changeFixed ceiling u) recipes (room ceiling u recipes space)
    aux l fields hl hr w report
  rw [resized u recipes space aux l fields ceiling w] at h
  have le := (Nat.le_add_left _ _).trans (WhirHonestWideOutput.dimensions u recipes space aux l fields w ok).2
  exact back u recipes space fields (answer (collectState u recipes space aux l fields) w) hl hr w le (passed u recipes space aux l fields w ok) h

theorem same (w : World) :
    compiled (value (WhirHonestQuerySelector.program aux l u recipes space fields) w) =
      selected u recipes space aux l fields w := by
  rw [WhirHonestRuleRisk.decoded]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamReport
