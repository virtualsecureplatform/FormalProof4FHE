module
public import FormalProof4FHE.HasteBoots.WhirHonestMainRelease
public import FormalProof4FHE.HasteBoots.WhirHonestWireReady
public import FormalProof4FHE.HasteBoots.WhirHonestWireBinding
public import FormalProof4FHE.HasteBoots.WhirHonestMainProtection
public import FormalProof4FHE.HasteBoots.WhirHonestFoldRelease

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWireRelease
open WhirLifetimeSearch (path)
open WhirHonestWireBinding (primary)
open WhirHonestAdaptivePlan (value)
open WhirHonestFoldRelease (linked setup)
open WhirHonestMainProtection (Protected Rounds)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirHonestAdaptiveWire (wire select pick)
open WhirHonestAdaptiveReport (Prepared config prepared)
open WhirHonestFoldWire (Bound Opening Report Ready Base release)
open WhirHonestFoldCache (Safe)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirCausalVerifier (RoundReport)
open WhirAuxFork (Parent)
open WhirRootRegistration (packets)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestQueryState (State finish collectState)
open WhirHonestQueryPhases (read)
open WhirHonestQuerySchedule (Job)
open WhirFixedAssignment (Fixed compiled)
open WhirGroundQueries (answer)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestStageBudget (configuration)
open WhirHonestAdaptiveRegistry (valid actual)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result c.k))
    (w : World) (a : Parent) (p : WhirForkVerifier.Wire c.k) (o : WhirForkVerifier.Output c.k)

def Output :=
  let _ := c.nz
  Report c hl hr prog w a p o ∧
    WhirStageAudit.Pair c.l c.z c.d c.fuel (packets c.reg) a w (history (step c.k) c.budget prog w).2 ∧
    RoundReport c.pow18 c.d c.budget c.fuel (wire c hl hr).stages c.ctx prog w a p o

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)
    (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (joint : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))

def result (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k) :=
  Output (compiled (finish u z rs)) posL posR joint w a p o

def Evidence (xs : List Observation) (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k) :=
  let c := compiled (finish u z rs)
  value (WhirHonestOuterRun.raw c) w = some (a,p,o) ∧
    path joint w = xs ++ path (primary c posL posR) w ∧
    (WhirHonestWireCollector.Framed u z.1 → WhirHonestWireKeys.Clean w xs) ∧
    WhirRootRegistration.root a = z.1.key ∧
    WhirHonestWireReady.Sampled u w z ∧
    WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w

private theorem applyAt (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k)
    {xs : List Observation}
    (hit : (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)))
    (pass : let _ := u.base.nz
            Prepared u.base.d u.base.ctx u.base.budget joint (pick u posL posR z rs) w a p o)
    (rep : let _ := u.base.nz
           let sel := pick u posL posR z rs
           let book := fun r => WhirHonestAdaptiveEntry.books ((compiled (finish u z rs)).reg.template r)
           WhirCausalVerifier.Report (index := u.base.index) u.base.pow18 u.base.d u.base.budget
             sel.fuel sel.attempts sel.stages u.base.ctx
             (WhirRootRegistration.source (fun r => (book r).1)
               (fun par => WhirTableInput.groups u.base.left u.base.rl posL par.aux))
             (WhirRootRegistration.source (fun r => (book r).2)
               (fun par => WhirTableInput.groups u.base.right u.base.rr posR par.aux)) joint w a p o)
    (rounds : let _ := u.base.nz
              RoundReport u.base.pow18 u.base.d u.base.budget (pick u posL posR z rs).fuel
                (pick u posL posR z rs).stages u.base.ctx joint w a p o)
    (ok : linked u posL posR z rs joint w)
    (safe : Safe (step u.base.k) joint u.base.budget u.base.d u.base.ctx w) :
    Evidence u posL posR z rs joint xs w a p o →
    Protected u joint z w → Rounds u joint z w → result u posL posR z rs joint w a p o := by
  have ready : Ready (compiled (finish u z rs)) posL posR joint w :=
    ⟨⟨ok.1.1,ok.2.1⟩,⟨ok.1.2,ok.2.2⟩⟩
  rintro ⟨raw,logs,clean,same,sampled,forest⟩ protect roundsOK
  have front := WhirHonestMainHeads.prepared (compiled (finish u z rs)) posL posR joint w a p o
    hit pass rep ready safe.1 safe.2
  have framed := WhirHonestWireReady.framed u w z rs a same sampled (front a p o hit)
  have bound := WhirHonestWireBinding.transfer (compiled (finish u z rs)) posL posR joint w a p o
    raw hit logs (clean framed) forest
  have sound := protect roundsOK rs front
  obtain ⟨report,pair⟩ := release (compiled (finish u z rs)) posL posR joint w a p o
    hit pass rep ready safe.1 safe.2 sound bound
  exact ⟨report,pair,rounds⟩

theorem atState (st : State) (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k)
    {xs : List Observation}
    (hit : (history (step u.base.k) u.base.budget joint w).1 = .inr (some (a,p,o)))
    (pass : let _ := u.base.nz
            Prepared u.base.d u.base.ctx u.base.budget joint (select u recipes space fields posL posR st) w a p o)
    (rep : let _ := u.base.nz
           let sel := select u recipes space fields posL posR st
           let book := actual u recipes space fields st
           WhirCausalVerifier.Report (index := u.base.index) u.base.pow18 u.base.d u.base.budget
             sel.fuel sel.attempts sel.stages u.base.ctx
             (WhirRootRegistration.source (fun r => (book r).1)
               (fun par => WhirTableInput.groups u.base.left u.base.rl posL par.aux))
             (WhirRootRegistration.source (fun r => (book r).2)
               (fun par => WhirTableInput.groups u.base.right u.base.rr posR par.aux)) joint w a p o)
    (rounds : let _ := u.base.nz
              RoundReport u.base.pow18 u.base.d u.base.budget (select u recipes space fields posL posR st).fuel
                (select u recipes space fields posL posR st).stages u.base.ctx joint w a p o)
    (ok : let _ := u.base.nz
          let cfg := configuration u recipes space fields posL posR st
          let j := WhirHonestQueryPhases.read u recipes space fields st.1
          (∀ t rs, WhirHonestStageSelection.Both u (step u.base.k) joint u.base.budget u.base.d u.base.ctx
            u.base.index cfg posL posR (j.1,t) rs w) ∧
          (∀ t rs, WhirHonestFoldSelection.Both u (step u.base.k) joint u.base.budget u.base.d u.base.ctx
            u.base.index cfg (j.1,t) rs w))
    (safe : Safe (step u.base.k) joint u.base.budget u.base.d u.base.ctx w) :
    let z := read u recipes space fields st.1
    Evidence u posL posR z st.2 joint xs w a p o →
    Protected u joint z w → Rounds u joint z w →
    result u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 joint w a p o := by
  exact applyAt u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2
    joint w a p o hit pass rep rounds
    ⟨ok.1 (WhirHonestQueryPhases.read u recipes space fields st.1).2 st.2,
      ok.2 (WhirHonestQueryPhases.read u recipes space fields st.1).2 st.2⟩ safe

end
end FormalProof4FHE.HasteBoots.WhirHonestWireRelease
