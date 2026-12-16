module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledJoint
import all FormalProof4FHE.HasteBoots.WhirHonestStreamReport
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSemantic
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWindowCalls

@[expose] public section
/-! Recover both table identities and all canonical PBS relations for the installed assignment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledTruth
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

open WhirHonestInstalledState (pre exactState)
open WhirHonestStreamPass (Pass dimensions)
open WhirHonestStreamInstalledJoint (Reported Complete)
open WhirHonestStreamReport (state back)
open WhirHonestStreamTruth (witnessed)
open WhirHonestStreamSemantic (certified recover)
open WhirHonestStreamEvidence (Report)
open WhirHonestAdaptivePlan (value)
open WhirHonestWireIndex (room changeFixed changeCase)
open WhirHonestWidePrice (ceiling)
open WhirHonestQueryState (decode)
open WhirFixedAssignment (compiled)
open WhirGroundQueries (answer)

def selected (w : World) :=
  compiled (decode u recipes space fields (answer (pre u recipes space aux l fields) w))

theorem extracted (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World)
    (report : Report u recipes space aux l fields hl hr w) :
    witnessed (selected u recipes space aux l fields w) w := by
  obtain ⟨a,p,o,raw,_,output⟩ := report
  exact state u recipes space fields (answer (pre u recipes space aux l fields) w)
    hl hr _ w a p o raw output

theorem resized (q : ℕ) (w : World) :
    selected (changeFixed q u) recipes (room q u recipes space) aux l fields w =
      changeCase q (selected u recipes space aux l fields w) := by
  have eq := congrArg (fun t => answer t w)
    (WhirHonestStreamPrefix.samePrefix q u recipes space aux l fields)
  exact (congrArg (fun t => compiled (decode (changeFixed q u) recipes
    (room q u recipes space) fields t)) eq).trans
      (WhirHonestWireLift.decodedAt q u recipes space fields _)


theorem original (w : World) (ok : Pass u recipes space aux l fields w)
    (rep : Reported u recipes space aux l fields w) :
    certified (selected u recipes space aux l fields w) w := by
  obtain ⟨hl,hr,report⟩ := rep
  have h := extracted (changeFixed ceiling u) recipes (room ceiling u recipes space)
    aux l fields hl hr w report
  rw [resized u recipes space aux l fields ceiling w] at h
  have le := (Nat.le_add_left _ _).trans (dimensions u recipes space aux l fields w ok).2.2
  refine recover _ w ?_ ok
  refine back u recipes space fields (answer (pre u recipes space aux l fields) w) hl hr w le ?_ h
  unfold Pass at ok
  exact WhirHonestWireLift.inner u _ _ w (WhirHonestInstalledRisk.passed u _ _ w ok)

theorem pick (w : World) :
    compiled (value (WhirHonestWindowCalls.pick u recipes space aux l fields) w) =
      selected u recipes space aux l fields w :=
  congrArg compiled (WhirHonestWindowCalls.computed w (pre u recipes space aux l fields)
    (decode u recipes space fields)).1

theorem installed (w : World) :
    compiled (WhirHonestQuerySelector.installed aux l u w
      (WhirHonestQuerySampling.selected u recipes space aux l fields w)) =
      selected u recipes space aux l fields w := by
  unfold selected
  rw [exactState]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledTruth
