module
public import FormalProof4FHE.HasteBoots.WhirHonestInstalledPacket
import all FormalProof4FHE.HasteBoots.WhirHonestNonceState
import all FormalProof4FHE.HasteBoots.WhirHonestOuterCost
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot

@[expose] public section
/-! The installed verifier can be reconstructed by a guarded, bounded collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstalledState
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGroundQueries (answer)
open WhirHonestQueryPhases (Prefix record read initial)
open WhirHonestQueryState (State decode finish)
open WhirHonestInstalledPacket (commit)
open WhirHonestInstalledRoots (extra)
open WhirHonestPhaseReplay (collect)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestFixedSampling (commands)
open WhirHonestQuerySelector (installed)
open WhirHonestQuerySampling (selected)
open WhirHonestNonceScope (Guarded pair)
open OracleProgram (Program)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

def pre : Program State := collect (record u recipes space aux l fields) fun t =>
  commit aux l u (read u recipes space fields t)

theorem guarded : Guarded (pre u recipes space aux l fields) := by
  unfold pre
  apply pair
  · unfold record
    apply pair
    · unfold initial WhirHonestRootSchedule.pick
      exact WhirHonestNonceRoots.initial _ _ _ _
    · exact fun _ => WhirHonestNonceState.produced u recipes space _
  · intro t
    unfold commit WhirHonestInstalledPacket.roots
    exact WhirHonestInstalledRoots.guarded _ _ _ _ _ _

def limit := commands l u + (extra l + budget l) + u.base.budget

theorem room : cost (pre u recipes space aux l fields) w + u.base.budget ≤ limit u l := by
  apply Nat.add_le_add_right
  unfold pre
  apply WhirHonestOuterCost.pair w _ _ (WhirHonestOuterCost.firstPass l w u recipes space aux fields)
  intro t
  unfold commit WhirHonestInstalledPacket.roots
  exact (WhirHonestInstalledRoots.exactRun _ _ _ _ _ _ w).2

private theorem run {A B : Type} (p : Program A) (f : A → Program B) :
    answer (collect p f) w = (answer p w,value (f (answer p w)) w) :=
  WhirHonestAdaptiveRoot.runCollect p f w

private theorem rebuild (p : Program Prefix) (j : WhirHonestQuerySchedule.Job u)
    (job : read u recipes space fields (answer p w) = WhirHonestInstalledJob.chosen u w j)
    (key : j.key = WhirHonestRegistryReplay.key aux l u w) :
    decode u recipes space fields (answer (collect p
      (fun t => commit aux l u (read u recipes space fields t))) w) = installed aux l u w j := by
  rw [run]
  unfold decode
  dsimp only
  rw [job]
  exact WhirHonestInstalledPacket.replay aux l u w j key

theorem exactState : decode u recipes space fields (answer (pre u recipes space aux l fields) w) =
    installed aux l u w (selected u recipes space aux l fields w) :=
  rebuild u recipes space aux l fields w (record u recipes space aux l fields)
    (selected u recipes space aux l fields w) (WhirHonestInstalledJob.job u recipes space aux l fields w)
    (WhirHonestInstalledJob.digest u recipes space aux l fields w)

end
end FormalProof4FHE.HasteBoots.WhirHonestInstalledState
