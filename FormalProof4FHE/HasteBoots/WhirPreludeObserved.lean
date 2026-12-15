module
public import FormalProof4FHE.HasteBoots.WhirPreludeTrace
public import FormalProof4FHE.HasteBoots.WhirLossMass

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeObserved
open InputIndexedOracle NativeTranscript OracleProgram ObservationReplay MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude Allowed rawBefore before monitored released)
open WhirSharedMachine (shared history view)
open WhirPreludeTrace (Good events change_world)
open WhirPreludeCases (tape truthful)
open WhirTerminalMachine (Job)
open WhirAuxFork (Parent)
open WhirForkExecution (Check split)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output pipeline)
open WhirMachineTransfer (original)
open WhirLossMass (logOf casesOf)
open scoped Classical
noncomputable section

variable {br ks : Setup} {index k n m : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (job : Parent → Job br ks n m k)

def guardMode : Prelude br ks index k :=
  { mode with gate := some fun l =>
      (match mode.gate with | none => True | some f => f l) ∧ Good pr fuel attempts mode job (tape l) }

theorem replay (w : World) :
    Good pr fuel attempts mode job
      (tape (events w (rawBefore pr fuel attempts br ks mode))) ↔
      Good pr fuel attempts mode job w := by
  let p := rawBefore pr fuel attempts br ks mode
  have h := (run_replay p).truthful (shared w)
  have agree := truthful h
  refine ⟨fun ok => change_world pr fuel attempts mode job ok ?_,
    fun ok => change_world pr fuel attempts mode job ok agree⟩
  have same := (run_replay p).replay (shared w) _ agree
  change Agrees (shared w) (run p (shared (tape (run p (shared w)).run.2))).run.2
  rw [same]
  exact h

theorem condition (w : World) :
    Allowed pr fuel attempts br ks (guardMode pr fuel attempts mode job) w ↔
      Allowed pr fuel attempts br ks mode w ∧ Good pr fuel attempts mode job w := by
  rw [← replay pr fuel attempts mode job w]
  rfl

theorem logged : WhirTerminalMachine.Logged pr fuel attempts (guardMode pr fuel attempts mode job) job := by
  intro w allow log st l x r y o hi hx hr hy ho
  exact WhirPreludeTrace.apply_good pr fuel attempts mode job
    ((condition pr fuel attempts mode job w).mp allow).2 hi hx hr hy ho

theorem weaker {w : World}
    (allowed : Allowed pr fuel attempts br ks (WhirLocalMachine.enforce pr fuel attempts mode job) w) :
    Allowed pr fuel attempts br ks (guardMode pr fuel attempts mode job) w :=
  (condition pr fuel attempts mode job w).mpr
    ⟨((WhirLocalMachine.condition pr fuel attempts mode job w).mp allowed).1,
      WhirPreludeTrace.of_link pr fuel attempts (WhirLocalMachine.enforce pr fuel attempts mode job) job
        (WhirLocalMachine.linked pr fuel attempts mode job) allowed⟩

theorem execution (w : World) :
    (run (before pr fuel attempts br ks (guardMode pr fuel attempts mode job)) (shared w)).run =
      let r := (run (before pr fuel attempts br ks mode) (shared w)).run
      (if Good pr fuel attempts mode job w then r.1 else none,r.2) := by
  have result (p : Prelude br ks index k) :
      (run (before pr fuel attempts br ks p) (shared w)).run =
        let r := (run (rawBefore pr fuel attempts br ks p) (shared w)).run
        (if Allowed pr fuel attempts br ks p w then r.1 else none,r.2) := by
    unfold before Allowed
    cases p.gate <;> simp [monitored]
  rw [result,result,show rawBefore pr fuel attempts br ks (guardMode pr fuel attempts mode job) =
    rawBefore pr fuel attempts br ks mode from rfl]
  by_cases allow : Allowed pr fuel attempts br ks mode w <;>
    by_cases ok : Good pr fuel attempts mode job w <;> simp [condition,allow,ok]

theorem same_calls (w : World) :
    events w (before pr fuel attempts br ks (guardMode pr fuel attempts mode job)) =
      events w (before pr fuel attempts br ks mode) :=
  by
    have eq := congrArg Prod.snd (execution pr fuel attempts mode job w)
    exact eq

variable [NeZero k] (q : ℕ) (pub : Public n m k) (tail : Parent → Wire k → Output k → Check Unit)

theorem same {w : World} (ok : Good pr fuel attempts mode job w) :
    (run (original pr fuel attempts (guardMode pr fuel attempts mode job) job pub tail) (shared w)).run =
    (run (original pr fuel attempts mode job pub tail) (shared w)).run := by
  have eq := execution pr fuel attempts mode job w
  simp only [ok,ite_true,Prod.mk.eta] at eq
  simp only [original,pipeline,WhirMultiplicity.prepare,WhirForkExecution.next,OracleProgram.run_bind,
    ObservationReplay.run_bind,eq]

def loss : Set World :=
  {w | (∃ x, (history OracleProgramMachine.step q
      (original pr fuel attempts mode job pub tail) w).1 = .inr (some x)) ∧
    ¬ Good pr fuel attempts mode job w}

theorem subset :
    loss pr fuel attempts mode job q pub tail ⊆
      WhirMachineTransfer.loss pr q fuel attempts mode job pub tail := by
  rintro w ⟨⟨x,hx⟩,bad⟩
  refine ⟨⟨x,hx⟩,fun ok => bad ?_⟩
  have hit := WhirForkVerifier.completed q _ w x hx
  unfold original pipeline at hit
  obtain ⟨_,boot,_⟩ := split hit
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨_,pre,_⟩ := split boot
  have allow := (released pr fuel attempts br ks mode pre).1
  exact ((condition pr fuel attempts mode job w).mp (weaker pr fuel attempts mode job
    ((WhirLocalMachine.condition pr fuel attempts mode job w).mpr ⟨allow,ok⟩))).2

theorem stable (w v : World)
    (eq : logOf (original pr fuel attempts mode job pub tail) q w =
      logOf (original pr fuel attempts mode job pub tail) q v)
    (h : w ∈ loss pr fuel attempts mode job q pub tail) :
    v ∈ loss pr fuel attempts mode job q pub tail := by
  obtain ⟨⟨x,hx⟩,bad⟩ := h
  rw [WhirLossMass.same_history _ _ eq] at hx
  refine ⟨⟨x,hx⟩,fun ok => bad (change_world pr fuel attempts mode job ok ?_)⟩
  have hit := WhirForkVerifier.completed q _ v x hx
  unfold original pipeline at hit
  obtain ⟨_,boot,_⟩ := split hit
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨_,pre,_⟩ := split boot
  have raw := (released pr fuel attempts br ks mode pre).2
  have agree : Agrees (shared w) (logOf (original pr fuel attempts mode job pub tail) q v) := by
    rw [← eq]
    exact (run_replay _).truthful _
  exact fun obs mem => agree obs (raw.2.subset mem)

theorem exact_mass :
    law (loss pr fuel attempts mode job q pub tail) =
      ∑ l ∈ casesOf (original pr fuel attempts mode job pub tail) q
        (loss pr fuel attempts mode job q pub tail),
        (256 : ENNReal)⁻¹ ^ (footprint (l.map view)).card :=
  WhirLossMass.total _ q _ (stable pr fuel attempts mode job q pub tail)

/-- Only reachable successful prelude logs released by the existing
gate have to be inspected. -/
def Certificate :=
  ∀ l ∈ WhirPreludeCases.logs (before pr fuel attempts br ks mode),
    Good pr fuel attempts mode job (tape l)

theorem no_loss (cert : Certificate pr fuel attempts mode job) :
    loss pr fuel attempts mode job q pub tail = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨⟨x,hx⟩,bad⟩
  have hit := WhirForkVerifier.completed q _ w x hx
  unfold original pipeline at hit
  obtain ⟨_,boot,_⟩ := split hit
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨_,pre,_⟩ := split boot
  apply bad
  apply (replay pr fuel attempts mode job w).mp
  have eq : events w (before pr fuel attempts br ks mode) =
      events w (rawBefore pr fuel attempts br ks mode) := by
    unfold events before
    cases mode.gate <;> simp [monitored]
  rw [← eq]
  exact cert _ (WhirPreludeCases.success pre.1)

/-- Only accepted, reachable transcripts need to be certified. -/
theorem zero_iff :
    law (loss pr fuel attempts mode job q pub tail) = 0 ↔
      casesOf (original pr fuel attempts mode job pub tail) q
        (loss pr fuel attempts mode job q pub tail) = ∅ := by
  rw [exact_mass]
  constructor
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro l hl
    have le := Finset.single_le_sum
      (f := fun xs : List Observation => (256 : ENNReal)⁻¹ ^ (footprint (xs.map view)).card)
      (fun _ _ => zero_le) hl
    rw [h] at le
    exact (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))) (le_antisymm le (zero_le))
  · intro h
    rw [h,Finset.sum_empty]

end
end FormalProof4FHE.HasteBoots.WhirPreludeObserved
