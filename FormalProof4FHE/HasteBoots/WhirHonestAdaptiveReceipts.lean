module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRegistry

@[expose] public section
/-! Recover stage draws and both main opening checks in the joint log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirTableInput (groups payload)
open WhirRootRegistration (packets)
open WhirLiftTerminal (jobs)
open WhirHonestQueryState (decode)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirForkExecution (Passed split returned)
open WhirHonestAdaptiveWire (wire select)
open WhirHonestAdaptiveReport (Prepared prepared)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirGroundQueries (answer)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirAuxFork (Parent)
noncomputable section

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)

def checks :=
  WhirWireAudit.checks c.l c.z c.pow18 c.d c.budget c.fuel c.reg
    (groups c.left c.rl hl) (groups c.right c.rr hr) c.x c.y c.lc c.rc
    (payload c.left c.rl hl) (payload c.right c.rr hr)

def Receipts (a : Parent) (w : World) (log : List Observation) :=
  WhirStageAudit.Pair c.l c.z c.d c.fuel (packets c.reg) a w log ∧
  WhirMuGate.Pair c.l c.z c.d c.fuel (packets c.reg) a w log ∧
  Passed w log (checks c hl hr a) ()

theorem recover {q : ℕ} {prog : OracleProgram.Program (Option (WhirForkVerifier.Result c.k))}
    {w : World} {a : Parent} {p : WhirForkVerifier.Wire c.k} {o : WhirForkVerifier.Output c.k}
    (ok : let _ := c.nz
          Prepared c.d c.ctx q prog (wire c hl hr) w a p o) :
    Receipts c hl hr a w (history (step c.k) q prog w).2 := by
  let _ := c.nz
  have boot := ok.1
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨⟨par,body⟩,pass,ret⟩ := split boot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned ret)
  let mode := WhirMuGate.audit c.l c.z c.d c.fuel c.attempts
    (WhirWirePrelude.extend c.mode (checks c hl hr)) (packets c.reg)
  have pair := WhirStageAudit.guarded c.l c.z c.d c.fuel c.attempts mode (packets c.reg)
    (jobs (wire c hl hr).stages)
  have anchors := WhirMuGate.guarded c.l c.z c.d c.fuel c.attempts
    (WhirWirePrelude.extend c.mode (checks c hl hr)) (packets c.reg) (jobs (wire c hl hr).stages)
  exact ⟨pair w _ par body pass,anchors w _ par body pass,WhirWirePrelude.ran c.d c.fuel c.attempts c.mode (checks c hl hr)
    (WhirLookupRegistration.released _ _ _ _ _ _ pass).2⟩

theorem floor {a : Parent} {w : World} {log : List Observation}
    (ok : Receipts c hl hr a w log) : (c.gl + c.gr) * 21 + 40 ≤ log.length := by
  have pass := ok.2.2
  unfold checks WhirWireAudit.checks at pass
  obtain ⟨_,_,_,left,right,len⟩ := WhirGroupBudget.parts pass
  have cost := (Nat.add_le_add (WhirGroupBudget.branch left) (WhirGroupBudget.branch right)).trans len
  omega

open WhirHonestQuerySchedule (Job)
open WhirHonestQueryState (finish)
open WhirHonestQueryPhases (read)
open WhirFixedAssignment (compiled)
open WhirHonestAdaptiveWire (pick)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

def recorded (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :=
  Receipts (compiled (finish u z rs)) posL posR

private theorem recordedOf (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    {prog : OracleProgram.Program (Option (WhirForkVerifier.Result u.base.k))}
    {w : World} {a : Parent} {p : WhirForkVerifier.Wire u.base.k} {o : WhirForkVerifier.Output u.base.k}
    (ok : let _ := u.base.nz
          Prepared u.base.d u.base.ctx u.base.budget prog (pick u posL posR z rs) w a p o) :
    recorded u posL posR z rs a w (history (step u.base.k) u.base.budget prog w).2 :=
  recover (compiled (finish u z rs)) posL posR ok

def Captured {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program State)
    (choose : State → Selection br ks index n m k)
    (check : State → Parent → World → List Observation → Prop) (size : ℕ) (w : World) :=
  let run := history (step k) q (program pow18 pr ctx q pre choose) w
  ∀ a p o, run.1 = .inr (some (a,p,o)) → check (answer pre w) a w run.2 ∧ size ≤ q

private theorem capture {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program State)
    (choose : State → Selection br ks index n m k)
    (check : State → Parent → World → List Observation → Prop) (size : ℕ) (w : World)
    (collect : ∀ st prog a p o, Prepared pr ctx q prog (choose st) w a p o →
      check st a w (history (step k) q prog w).2)
    (minimum : ∀ st a log, check st a w log → size ≤ log.length) :
    Captured pow18 pr ctx q pre choose check size w := by
  unfold Captured
  intro run a p o hit
  have pass := collect _ _ _ _ _ (prepared pow18 pr ctx q pre choose hit)
  exact ⟨pass,(minimum _ _ _ pass).trans (OracleMachineExposure.log_length_le _ _ _ _)⟩

def evidence (st : State) :=
  recorded u posL posR (read u recipes space fields st.1) st.2

private theorem minimum (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (w : World) (a : Parent) (log : List Observation) (ok : recorded u posL posR z rs a w log) :
    (u.base.gl + u.base.gr) * 21 + 40 ≤ log.length :=
  floor (compiled (finish u z rs)) posL posR ok

theorem state (w : World) :
    let _ := u.base.nz
    Captured u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
      (select u recipes space fields posL posR) (evidence u recipes space fields posL posR)
      ((u.base.gl + u.base.gr) * 21 + 40) w := by
  intro inst
  refine capture _ _ _ _ _ _ _ _ _ ?_ ?_
  · intro st prog a p o ok
    exact recordedOf u posL posR (read u recipes space fields st.1) st.2
      (prog := prog) (p := p) (o := o) ok
  · intro st a log ok
    exact minimum u posL posR (read u recipes space fields st.1) st.2 w a log ok

open WhirHonestAdaptiveRegistry (valid actual)
open WhirHonestQueryState (preflight)
open WhirHonestRecipeSelection (FirstOnly)

theorem aligned (guard : preflight u.base = true) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e, WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) := by
  obtain ⟨hq,hn,_,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp guard
  by_cases fit : (u.base.gl + u.base.gr) * 21 + 40 ≤ u.base.budget
  · exact WhirHonestAdaptiveRegistry.aligned u recipes space aux l fields posL posR hq hn
      (by omega) (by omega)
  refine ⟨∅,?_,?_⟩
  · rw [measure_empty,zero_add]
    exact le_trans le_add_self (WhirHonestAdaptiveState.reserve (n := u.base.n) (gl := 0) (gr := 0)
      u.base.pow18 _ hq hn (by decide) (by decide))
  · intro w _ _ a p o done
    exact (fit (state u recipes space aux l fields posL posR w a p o done).2).elim

theorem bounded (first : FirstOnly l) (guard : preflight u.base = true) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields posL posR guard
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts
