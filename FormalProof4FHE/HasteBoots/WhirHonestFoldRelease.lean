module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldWire
public import FormalProof4FHE.HasteBoots.WhirHonestFoldCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldRelease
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
  Opening c prog w → Bound c hl hr prog w a →
    Report c hl hr prog w a p o ∧
    WhirStageAudit.Pair c.l c.z c.d c.fuel (packets c.reg) a w (history (step c.k) c.budget prog w).2 ∧
    RoundReport c.pow18 c.d c.budget c.fuel (wire c hl hr).stages c.ctx prog w a p o

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)
    (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (joint : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))

def setup :=
  let _ := u.base.nz
  config u.base.pow18 u.base.d u.base.ctx u.base.budget (pick u posL posR z rs).stages

def linked (w : World) :=
  let _ := u.base.nz
  let cfg := setup u posL posR z rs
  WhirHonestStageSelection.Both u (step u.base.k) joint u.base.budget u.base.d u.base.ctx
    u.base.index cfg posL posR z rs w ∧
  WhirHonestFoldSelection.Both u (step u.base.k) joint u.base.budget u.base.d u.base.ctx
    u.base.index cfg z rs w

def result (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k) :=
  Output (compiled (finish u z rs)) posL posR joint w a p o

private theorem applyAt (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k)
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
    result u posL posR z rs joint w a p o := by
  have ready : Ready (compiled (finish u z rs)) posL posR joint w :=
    ⟨⟨ok.1.1,ok.2.1⟩,⟨ok.1.2,ok.2.2⟩⟩
  intro sound bound
  obtain ⟨report,pair⟩ := release (compiled (finish u z rs)) posL posR joint w a p o
    hit pass rep ready safe.1 safe.2 sound bound
  exact ⟨report,pair,rounds⟩

theorem atState (st : State) (w : World) (a : Parent) (p : WhirForkVerifier.Wire u.base.k)
    (o : WhirForkVerifier.Output u.base.k)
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
    result u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 joint w a p o := by
  exact applyAt u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2
    joint w a p o hit pass rep rounds
    ⟨ok.1 (WhirHonestQueryPhases.read u recipes space fields st.1).2 st.2,
      ok.2 (WhirHonestQueryPhases.read u recipes space fields st.1).2 st.2⟩ safe

/-- Joint events supplying the extraction, stage and cache inputs to atState. -/
def Protected (w : World) :=
  let _ := u.base.nz
  valid u recipes space aux l fields posL posR w
      (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) ∧
  WhirHonestStageBudget.stage u recipes space aux l fields posL posR
      (configuration u recipes space fields posL posR (answer (collectState u recipes space aux l fields) w)) w ∧
  WhirHonestFoldBudget.stage u recipes space aux l fields posL posR
      (configuration u recipes space fields posL posR (answer (collectState u recipes space aux l fields) w)) w ∧
  Safe (step u.base.k) (program u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR))
    u.base.budget u.base.d u.base.ctx w

theorem aligned (guard : WhirHonestQueryState.preflight u.base = true) :
    ∃ e : Set World, law e ≤ 1 / 2^81 ∧
      ∀ w ∉ e,
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      Protected u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  have hq := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp guard).1
  obtain ⟨e,se,he⟩ := WhirHonestFoldBudget.aligned u recipes space aux l fields posL posR guard
  obtain ⟨f,sf,hf⟩ := WhirHonestFoldCache.bound (step u.base.k) start u.base.budget
    u.base.d u.base.ctx hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans ((add_le_add le_rfl (sf.trans ?_)).trans se),?_⟩
  · exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left
      (pow_le_pow_right₀ (by norm_num) (by decide : 135 ≤ 200)) _) bot_le
  intro w out matchRoot
  obtain ⟨v,h,g⟩ := he w (fun b => out (.inl b)) matchRoot
  exact ⟨v,h,g,hf w (fun b => out (.inr b))⟩

theorem selected (first : WhirHonestRecipeSelection.FirstOnly l)
    (guard : WhirHonestQueryState.preflight u.base = true) :
    ∃ e : Set World, law e ≤ 1 / 2^81 ∧
      ∀ w ∉ e, Protected u recipes space aux l fields posL posR w := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields posL posR guard
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldRelease
