module
public import FormalProof4FHE.HasteBoots.WhirHonestWireRun
public import FormalProof4FHE.HasteBoots.WhirHonestWireRelease
public import FormalProof4FHE.HasteBoots.WhirHonestWireBudget

@[expose] public section
/-! Combine the collector and the accepted primary log without assuming spare commands. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireReport
open WhirHonestWireRun (Matched)
open WhirHonestWireRelease (Evidence result)
open WhirLifetimeSearch (path)
open WhirHonestWireBudget (Guarded)
open WhirHonestMainProtection (Rounds)
open WhirHonestRecipeSelection (FirstOnly)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestOuterRun (core)
open WhirHonestAdaptivePlan (value)
open WhirHonestQueryPhases (read)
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
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

def Report (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let st := answer pre w
  let z := WhirHonestQueryPhases.read u recipes space fields st.1
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∃ a p o, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) ∧
    (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) ∧
    (Rounds u joint z w → result u posL posR z st.2 joint w a p o)

private theorem evidence (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (joint : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))
    (xs : List Observation) (w : World) (a : WhirAuxFork.Parent)
    (p : WhirForkVerifier.Wire u.base.k) (o : WhirForkVerifier.Output u.base.k)
    (ok : value (WhirHonestWireRun.innerRaw u z rs) w = some (a,p,o))
    (logs : let _ := u.base.nz
            path joint w = xs ++ path (core u.base.pow18 u.base.d u.base.ctx u.base.budget
              (WhirHonestAdaptiveWire.pick u posL posR z rs)) w)
    (clean : WhirHonestWireCollector.Framed u z.1 → WhirHonestWireKeys.Clean w xs)
    (same : WhirRootRegistration.root a = z.1.key)
    (sampled : WhirHonestWireReady.Sampled u w z)
    (safe : WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w) :
    Evidence u posL posR z rs joint xs w a p o :=
  ⟨ok,logs,clean,same,sampled,safe⟩

private theorem rootAt (st : WhirHonestQueryState.State) (a : WhirAuxFork.Parent)
    (h : WhirRootRegistration.root a = st.1.1 0) :
    WhirRootRegistration.root a = (WhirHonestQueryPhases.read u recipes space fields st.1).1.key :=
  h.trans (WhirHonestWireReady.key u recipes space fields st).symm

private theorem evidenceAt (st : WhirHonestQueryState.State)
    (joint : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))
    (xs : List Observation) (w : World) (a : WhirAuxFork.Parent)
    (p : WhirForkVerifier.Wire u.base.k) (o : WhirForkVerifier.Output u.base.k)
    (ok : value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o))
    (logs : let _ := u.base.nz
            path joint w = xs ++ path (core u.base.pow18 u.base.d u.base.ctx u.base.budget
              (select u recipes space fields posL posR st)) w)
    (clean : WhirHonestWireCollector.Framed u (WhirHonestQueryPhases.read u recipes space fields st.1).1 →
      WhirHonestWireKeys.Clean w xs)
    (same : WhirRootRegistration.root a = st.1.1 0)
    (sampled : WhirHonestWireReady.Sampled u w (WhirHonestQueryPhases.read u recipes space fields st.1))
    (safe : WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w) :
    Evidence u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1)
      st.2 joint xs w a p o :=
  evidence u posL posR _ _ joint xs w a p o ok logs clean
    (rootAt u recipes space fields st a same) sampled safe

private theorem fromPrefix (pre : OracleProgram.Program WhirHonestQueryState.State)
    (w : World) (a : WhirAuxFork.Parent)
    (p : WhirForkVerifier.Wire u.base.k) (o : WhirForkVerifier.Output u.base.k) :
    let _ := u.base.nz
    let st := answer pre w
    let sel := select u recipes space fields posL posR
    let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    let z := WhirHonestQueryPhases.read u recipes space fields st.1
    value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) →
    (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) →
    (WhirHonestWireCollector.Framed u z.1 → WhirHonestWireKeys.Clean w (path pre w)) →
    WhirHonestAdaptiveRoot.Bound u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel w →
    WhirHonestWireReady.Sampled u w z →
    WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w →
    Evidence u posL posR z st.2 joint (path pre w) w a p o := by
  intro inst st sel joint z ok hit clean root sampled safe
  exact evidenceAt u recipes space fields posL posR st joint (path pre w) w a p o ok
    (WhirHonestWireTrees.concat w pre
      (fun x => core u.base.pow18 u.base.d u.base.ctx u.base.budget (sel x)))
    clean (root a p o hit) sampled safe

private theorem combine (pre : OracleProgram.Program WhirHonestQueryState.State) (w : World) :
    let _ := u.base.nz
    let sel := select u recipes space fields posL posR
    let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    let st := answer pre w
    let z := WhirHonestQueryPhases.read u recipes space fields st.1
    let cfg := WhirHonestStageBudget.configuration u recipes space fields posL posR st
    let book := WhirHonestAdaptiveRegistry.actual u recipes space fields st
    (∃ v, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some v ∧
      (history (step u.base.k) u.base.budget joint w).1 = .inr (some v)) →
    (WhirHonestWireCollector.Framed u z.1 → WhirHonestWireKeys.Clean w (path pre w)) →
    WhirHonestAdaptiveRoot.Bound u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel w →
    WhirHonestWireReady.Sampled u w z →
    WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w →
    WhirHonestAdaptivePBS.verified u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
      (WhirRootRegistration.source (fun r => (book r).1)
        (fun par => WhirTableInput.groups u.base.left u.base.rl posL par.aux))
      (WhirRootRegistration.source (fun r => (book r).2)
        (fun par => WhirTableInput.groups u.base.right u.base.rr posR par.aux)) w →
    (∀ x, (history (step u.base.k) u.base.budget joint w).1 = .inr (some x) →
      ∀ t rs, WhirHonestStageSelection.Both u (step u.base.k) joint u.base.budget u.base.d u.base.ctx
        u.base.index cfg posL posR (z.1,t) rs w) →
    (∀ x, (history (step u.base.k) u.base.budget joint w).1 = .inr (some x) →
      ∀ t rs, WhirHonestFoldSelection.Both u (step u.base.k) joint u.base.budget u.base.d u.base.ctx
        u.base.index cfg (z.1,t) rs w) →
    WhirHonestFoldCache.Safe (step u.base.k) joint u.base.budget u.base.d u.base.ctx w →
    WhirHonestMainProtection.Protected u joint z w →
    ∃ a p o, value (WhirHonestWireRun.selectedRaw u recipes space fields st) w = some (a,p,o) ∧
      (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)) ∧
      (Rounds u joint z w → result u posL posR z st.2 joint w a p o) := by
  intro inst sel joint st z cfg book matched clean root sampled forest valid stage fold safe protect
  obtain ⟨⟨a,p,o⟩,ok,hit⟩ := matched
  refine ⟨a,p,o,ok,hit,?_⟩
  have ev := fromPrefix u recipes space fields posL posR pre w a p o ok hit
    clean root sampled forest
  have pass := WhirHonestAdaptiveReport.prepared u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel hit
  have reports := valid a p o hit
  exact WhirHonestWireRelease.atState u recipes space fields posL posR joint st w a p o
    hit pass reports.1 reports.2 ⟨stage _ hit,fold _ hit⟩ safe ev protect

theorem aligned (w : World)
    (matchRoot : WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w)
    (matched : Matched u recipes space aux l fields posL posR w)
    (guard : Guarded u recipes space aux l fields posL posR w) :
    Report u recipes space aux l fields posL posR w := by
  let g := guard.1.1
  exact combine u recipes space fields posL posR (collectState u recipes space aux l fields) w matched
    (WhirHonestWireCollector.clean w u recipes space aux l fields)
    (WhirHonestAdaptiveRoot.ofSame aux l u recipes space fields w posL posR matchRoot)
    guard.2.2 guard.2.1 g.1 g.2.1 g.2.2.1 g.2.2.2 guard.1.2

theorem release (w : World) (first : FirstOnly l)
    (matched : Matched u recipes space aux l fields posL posR w)
    (guard : Guarded u recipes space aux l fields posL posR w) :
    Report u recipes space aux l fields posL posR w :=
  aligned u recipes space aux l fields posL posR w
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first) matched guard

end
end FormalProof4FHE.HasteBoots.WhirHonestWireReport
