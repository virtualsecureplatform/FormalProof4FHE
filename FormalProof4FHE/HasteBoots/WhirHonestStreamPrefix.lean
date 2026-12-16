module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSemantic
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInstalled
import all FormalProof4FHE.HasteBoots.WhirHonestWireTrees
import all FormalProof4FHE.HasteBoots.WhirHonestWireCollector

@[expose] public section
/-! Preserve the separately installed root pass under budget changes and prove log cleanliness. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamPrefix
open WhirHonestWireTrees (Good concat)
open WhirHonestWireKeys (join)
open WhirHonestWireStream (Front)
open WhirHonestPhaseReplay (collect log)
open WhirGroundQueries (answer)
open OracleProgram (Program)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryPhases (read task job)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (State collectState)
open WhirHonestQueryPhases (record initial trace capture)
open WhirHonestFixedSampling (Task)
open WhirJointQueries (Seed Nonce powInput)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
noncomputable section


open WhirHonestWireTrees (chain selector one blank)
open WhirHonestWireCollector (pair first front)
open WhirHonestInstalledState (pre)
open WhirHonestInstalledPacket (commit)
open WhirHonestWireIndex (room changeFixed)
open WhirHonestWirePrefix (move recorded decoded repack sameLocation)
open WhirHonestAdaptivePlan (Packet)
open WhirHonestAdaptiveRisk (placed)

variable (q : ℕ)
variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def emit (p : Packet u) (x : {x // Within u p.root x}) :=
  let f := WhirHonestRegistryPlacement.install u p.root x.1 x.2
  WhirHonestInstalledRoots.program l aux (compiled f) u.aux
    (WhirHonestCompiledFields.br f (WhirHonestPackageSampler.left p.plan))
    (WhirHonestCompiledFields.ks f (WhirHonestPackageSampler.right p.plan))

theorem emitEq (p : Packet u) :
    emit (changeFixed q u) aux l (repack q u p) (placed (changeFixed q u) (repack q u p)) =
      emit u aux l p (placed u p) := by
  rw [sameLocation]
  rfl

theorem committed (a : Job u) (w : World) :
    commit aux l (changeFixed q u) (move q u a,w) = commit aux l u (a,w) :=
  emitEq q (WhirHonestQueryState.base u (a,w)) aux l (WhirHonestQueryState.packet u (a,w))

theorem samePrefix :
    pre (changeFixed q u) recipes (room q u recipes space) aux l fields =
      pre u recipes space aux l fields := by
  unfold pre
  refine congrArg₂ (fun p f => collect p f) (recorded q u recipes space aux l fields) ?_
  funext t
  erw [decoded q u recipes space fields]
  exact committed q u aux l _ _

private theorem roots (w : World) (c : WhirLogSelection.Case) (a b d : WhirOtp.Memory) :
    Good w (WhirHonestInstalledRoots.program l aux c a b d) := by
  unfold WhirHonestInstalledRoots.program
  split
  · exact WhirHonestWireTrees.schedule _ _ _ _ _ _ _
  apply chain w (selector _ _ _ _ _)
  intro r
  unfold WhirHonestInstalledRoots.allRows WhirHonestDrawRoots.collect
  apply chain w (one _ _ _ _ _)
  intro x
  apply chain w (one _ _ _ _ _)
  intro y
  apply chain w (one _ _ _ _ _)
  intro z
  apply chain w (one _ _ _ _ _)
  exact fun _ => blank _ _

open WhirHonestWireCollector (Framed)

theorem clean (w : World) (h : Framed u
    (read u recipes space fields (answer (pre u recipes space aux l fields) w).1).1) :
    Good w (pre u recipes space aux l fields) := by
  unfold pre at h ⊢
  rw [first] at h
  apply pair
  · exact front w u recipes space fields (initial u recipes aux l) h
      (WhirHonestWireTrees.earlyInitial _ _ _ _ _)
  · unfold commit WhirHonestInstalledPacket.roots
    exact roots aux l w _ _ _ _

theorem common (w : World) :
    (answer (pre u recipes space aux l fields) w).1 =
      (answer (collectState u recipes space aux l fields) w).1 := by
  unfold pre collectState
  rw [first,first]

private theorem transport (p r : Program State) (f : Program Roots)
    (eq : ∀ w, (answer p w).1 = (answer r w).1)
    (good : WhirHonestFallbackTape.Live u recipes space fields r)
    (start : WhirHonestFallbackTape.First r f) :
    WhirHonestFallbackTape.Live u recipes space fields p ∧ WhirHonestFallbackTape.First p f := by
  constructor
  · intro w
    rw [eq]
    exact good w
  · intro w
    rw [eq]
    exact start w

private theorem both :
    WhirHonestFallbackTape.Live u recipes space fields (pre u recipes space aux l fields) ∧
    WhirHonestFallbackTape.First (pre u recipes space aux l fields) (initial u recipes aux l) :=
  transport u recipes space fields _ _ _ (common u recipes space aux l fields)
    (WhirHonestFallbackTape.sampled u recipes space aux l fields)
    (WhirHonestFallbackTape.roots u recipes space aux l fields)

theorem live : WhirHonestFallbackTape.Live u recipes space fields (pre u recipes space aux l fields) :=
  (both u recipes space aux l fields).1

theorem initialRoots : WhirHonestFallbackTape.First (pre u recipes space aux l fields)
    (initial u recipes aux l) :=
  (both u recipes space aux l fields).2

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamPrefix
