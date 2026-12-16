module
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRisk

@[expose] public section
/-! The first linear challenge already forces positive sampling fuel on accepted runs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireFuel
open WhirForkExecution (Passed scalar)
open WhirHonestOuterTransfer (limit)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Result)
open WhirHonestQueryRule (verifier)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestAdaptiveWire (select)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem positive (pr : Digest) (fuel : ℕ) (tag pre : Input) (w : World) (log : List Observation)
    (x : Input × WhirGoldFour.K) (ok : Passed w log (scalar pr fuel tag pre) x) : 0 < fuel := by
  cases fuel with
  | zero =>
    have no : none = some x := ok.1
    contradiction
  | succ => exact Nat.succ_pos _

private theorem prepared {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pr ctx : Digest) (q : ℕ) (prog : OracleProgram.Program (Option (Result k)))
    (s : Selection br ks index n m k) (w : World) (a : WhirAuxFork.Parent)
    (p : WhirForkVerifier.Wire k) (o : WhirForkVerifier.Output k)
    (pass : WhirHonestAdaptiveReport.Prepared pr ctx q prog s w a p o) : 0 < s.fuel := by
  have run := pass.2
  unfold WhirForkVerifier.verify at run
  obtain ⟨_,_,rest⟩ := WhirForkExecution.split run
  obtain ⟨x,h,_⟩ := WhirForkExecution.split rest
  exact positive pr s.fuel _ _ w _ x h

theorem accepted (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    0 < u.base.fuel := by
  let _ := u.base.nz
  obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
  obtain ⟨⟨a,p,o⟩,hit⟩ := WhirHonestOuterTransfer.transfer u recipes space aux l fields hl hr w ok
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields hl hr
  have pass := WhirHonestAdaptiveReport.prepared u.base.pow18 u.base.d u.base.ctx (limit u l) pre sel hit
  exact prepared u.base.d u.base.ctx (limit u l) _ (sel (answer pre w)) w a p o pass

end
end FormalProof4FHE.HasteBoots.WhirHonestWireFuel
