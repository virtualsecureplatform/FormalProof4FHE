module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRootWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (State)
open OracleProgram (Program bind run)
open MeasureTheory
noncomputable section

private theorem advance_bind_agrees {M B : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (s : State)
    (t u : Tape) (same : t s.cursor = u s.cursor) (f g : State → Program B)
    (next : ∀ v : State, v.cursor ≤ s.cursor+1 → f v = g v) :
    bind (advanceProgram bundle d a t s) f = bind (advanceProgram bundle d a u s) g := by
  unfold advanceProgram
  split
  · simp only [NativeProgramComposition.bind_assoc,OracleProgram.bind]
    apply congrArg
    funext answer
    exact next _ (Nat.le_succ _)
  · cases stopped : s.machine.stopped with
    | some _ => simpa only [PrivateCoinByteMachine.tick,stopped,OracleProgram.bind] using next s (Nat.le_succ _)
    | none =>
      cases selected : a.code[s.machine.pc]? with
      | none => simp only [PrivateCoinByteMachine.tick,stopped,selected,OracleProgram.bind]; exact next _ (Nat.le_succ _)
      | some instruction =>
        cases instruction with
        | coin dst =>
          simp only [PrivateCoinByteMachine.tick,stopped,selected,OracleProgram.bind,same]
          exact next _ le_rfl
        | base ins =>
          simp only [PrivateCoinByteMachine.tick,stopped,selected,NativeProgramComposition.bind_assoc,OracleProgram.bind]
          apply congrArg
          funext machine
          exact next _ (Nat.le_succ _)

private theorem prefix_bind_agrees {M B : Type} (bundle : Bundle) (pre : Program (Deployment M)) (a : Machine)
    (t u : Tape) (n : ℕ) (agree : ∀ i < n, t i = u i)
    (f g : Deployment M × State → Program B) (same : ∀ d s, s.cursor ≤ n → f (d,s) = g (d,s)) :
    bind (prefixProgram bundle pre a t n) f = bind (prefixProgram bundle pre a u n) g := by
  induction n generalizing f g with
  | zero =>
    simp only [prefixProgram,NativeProgramComposition.bind_assoc,OracleProgram.bind]
    apply congrArg
    funext d
    exact same _ _ le_rfl
  | succ n ih =>
    simp only [prefixProgram,NativeProgramComposition.bind_assoc]
    apply ih (fun i h => agree i (Nat.lt_succ_of_lt h))
    intro d s cursor
    simp only [OracleProgram.bind]
    apply advance_bind_agrees _ _ _ _ _ _ (agree _ (Nat.lt_succ_of_le cursor))
    exact fun v hv => same d v (hv.trans (Nat.succ_le_succ cursor))

/-- The first n private coin bytes determine the entire n-tick oracle program,
including branches with oracle answers different from those on the sampled run. -/
theorem prefix_program_selected {M : Type} (bundle : Bundle) (pre : Program (Deployment M)) (a : Machine)
    (n : ℕ) (t : Tape) :
    prefixProgram bundle pre a (PrivateCoinProgramPrefix.restore n (PrivateCoinProgramPrefix.select n t)) n =
      prefixProgram bundle pre a t n := by
  have unit {A : Type} (p : Program A) : bind p Program.pure = p := by
    induction p with
    | pure => rfl
    | start _ _ ih => exact congrArg _ ih
    | read _ _ _ _ ih => exact congrArg _ (funext ih)
    | hash _ _ ih => exact congrArg _ (funext ih)
  rw [←unit (prefixProgram bundle pre a _ n),←unit (prefixProgram bundle pre a t n)]
  apply prefix_bind_agrees
  · intro i h
    simp [PrivateCoinProgramPrefix.restore,PrivateCoinProgramPrefix.select,h]
  · intros; rfl

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- A fixed-program bound for a persistent event lifts to all adaptive horizons
with no extra factor for private coins, submissions or horizons. -/
theorem lifetime_program_risk_on (coins : Measure Tape) (keep : Tape × World → Prop)
    (event : Program (Deployment M × State) → World → Prop) (rate : ENNReal)
    (continued : ∀ e n, keep e → event (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2 →
      event (prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)) e.2)
    (bounded : ∀ p, law {w | event p w} ≤ rate * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | keep e ∧ ∃ n, event (prefixProgram ctx.bundle pre a e.1 n) e.2} ≤
      rate * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  intro pre μ
  let prog := fun t n => prefixProgram ctx.bundle pre a t n
  let fail := fun n => {e : Tape × World | event (prog e.1 n) e.2}
  let kept := fun n => {e | keep e} ∩ fail n
  have grow : Monotone kept := by
    apply monotone_nat_of_le_succ
    intro n e h
    exact ⟨h.1,continued e n h.1 h.2⟩
  rw [show {e | keep e ∧ ∃ n, event (prog e.1 n) e.2} = ⋃ n, kept n by ext; simp [kept,fail,exists_and_left],grow.measure_iUnion]
  apply iSup_le
  intro n
  let slice := fun values => {w | event (prog (PrivateCoinProgramPrefix.restore n values) n) w}
  let qty := fun (e : Tape × World) => (observationWork (history ctx.bundle pre a e n) : ENNReal)
  have measured : Measurable qty := PrivateCoinScores.score_measurable
    (fun t => OracleProgram.run_replay (prog t n)) (prefix_finite ctx.bundle pre a n)
    (fun packet => (observationWork packet.2 : ENNReal))
  have eqn : fail n = {e : Tape × World | e.2 ∈ slice (PrivateCoinProgramPrefix.select n e.1)} := by
    ext e
    simp only [fail,slice,prog,prefix_program_selected,Set.mem_ofPred_eq]
  apply (measure_mono (show kept n ⊆ fail n from Set.inter_subset_right)).trans
  rw [eqn]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable n) slice
    (fun t => rate * ∫⁻ w, qty (t,w) ∂law) (fun t => by
      simpa only [slice,prog,prefix_program_selected] using bounded (prog t n))).trans
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' measured),←lintegral_prod _ measured.aemeasurable]
  apply mul_le_mul' le_rfl
  exact lintegral_mono (fun e => le_iSup (fun j => (observationWork (history ctx.bundle pre a e j) : ENNReal)) n)

/-- A fixed-program bound for a persistent event lifts to all adaptive horizons
with no extra factor for private coins, submissions or horizons. -/
theorem lifetime_program_risk (coins : Measure Tape)
    (event : Program (Deployment M × State) → World → Prop) (rate : ENNReal)
    (continued : ∀ p (k : Deployment M × State → Program (Deployment M × State)) w,
      event p w → event (bind p k) w)
    (bounded : ∀ p, law {w | event p w} ≤ rate * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, event (prefixProgram ctx.bundle pre a e.1 n) e.2} ≤
      rate * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  simpa using lifetime_program_risk_on ctx key decode a coins (fun _ => True) event rate
    (fun e n _ h => continued _ _ _ h) bounded

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
