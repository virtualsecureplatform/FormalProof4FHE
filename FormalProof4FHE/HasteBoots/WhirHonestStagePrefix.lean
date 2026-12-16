module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveStage
public import FormalProof4FHE.HasteBoots.WhirHonestNonceRoots
public import FormalProof4FHE.HasteBoots.WhirHonestNonceSampler
public import FormalProof4FHE.HasteBoots.WhirHonestQueryState
import all Init.Data.String.Defs

@[expose] public section
/-! The selector for both stage plans stops after the lookup producer.
Its result and cost are projections of the existing collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStagePrefix
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirHonestPhaseReplay (Log log collect)
open WhirHonestQueryPhases (initial read job task)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryState (State collectState)
open WhirHonestNonceScope (Early pair logged reserved stageFresh)
open WhirHonestAdaptiveStage (Fresh)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open OracleProgram (Program)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

abbrev Prefix := Roots × Log

def pick : Program Prefix := collect (initial u recipes aux l) fun rs =>
  log (WhirHonestJointHistory.produce u.base.d u.base.fuel (task u recipes fields rs))

def selected (t : Prefix) := job u recipes space (task u recipes fields t.1) t.2

theorem early : Early (pick u recipes aux l fields) := by
  unfold pick
  apply pair
  · unfold initial WhirHonestRootSchedule.pick
    exact WhirHonestNonceRoots.earlyInitial _ _ _ _
  · intro rs
    apply logged
    unfold WhirHonestJointHistory.produce
    exact WhirHonestNonceSampler.earlyProducer _ _ _ _ _ _ _ _ _

def labels := [WhirLiftPhysical.tag,WhirStageTrial.betaTag,WhirRowSearch.multiLabel,
  WhirGamma.firstTag,WhirGamma.secondTag]

theorem fresh (pr : Digest) (w : World) (tag : Input) (ok : tag ∈ labels) :
    Fresh (pick u recipes aux l fields) pr tag w := by
  have h : reserved tag := by
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl <;>
      unfold reserved WhirHonestNonceScope.stagePair <;> decide +kernel
  exact fun pre head => stageFresh (early u recipes aux l fields) w pr tag pre head h

def PrefixOf (p : Program Prefix) (c : Program State) :=
  ∀ w, let st := answer c w
       answer p w = (st.1.1,st.1.2.1) ∧ (path p w).length ≤ (path c w).length

private theorem nested (p : Program Roots) (f : Roots → Program Log) (g : Roots → Log → Program Log)
    (h : WhirHonestQueryPhases.Prefix → Program (WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)) :
    PrefixOf (collect p f) (collect (collect p (fun a => collect (f a) (g a))) h) := by
  intro w
  simp only [answer,path,collect,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.length_append,List.length_nil,
    Nat.add_zero]
  exact ⟨trivial,by omega⟩

theorem projected : PrefixOf (pick u recipes aux l fields) (collectState u recipes space aux l fields) := by
  unfold pick collectState WhirHonestQueryPhases.record WhirHonestQueryPhases.trace
    WhirHonestQueryPhases.capture
  exact nested _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestStagePrefix
