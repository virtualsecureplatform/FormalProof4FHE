module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryPrefix
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRequestBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (State initialise)
open OracleProgram (Program run runPrefix bind)
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalVerifier
open MeasureTheory
noncomputable section

private theorem prefix_finished {A : Type} (prog : Program A) (w : World) (fuel : ℕ)
    (enough : (run prog w).run.2.length ≤ fuel) :
    (runPrefix fuel prog w).run = (.inr (run prog w).run.1,(run prog w).run.2) := by
  induction prog generalizing fuel with
  | pure x => cases fuel <;> rfl
  | start input next ih =>
    change (run next w).run.2.length+1 ≤ fuel at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      change ((runPrefix fuel next w).run.1,[_]++(runPrefix fuel next w).run.2) = _
      rw [ih fuel (by omega)]
      rfl
  | read input offset count next ih =>
    let ans := InputIndexedOracle.bytes w input offset count
    change (run (next ans) w).run.2.length+1 ≤ fuel at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      change ((runPrefix fuel (next ans) w).run.1,[_]++(runPrefix fuel (next ans) w).run.2) = _
      rw [ih ans fuel (by omega)]
      rfl
  | hash input next ih =>
    let ans := InputIndexedOracle.sha512 w input
    change (run (next ans) w).run.2.length+1 ≤ fuel at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      change ((runPrefix fuel (next ans) w).run.1,[_]++(runPrefix fuel (next ans) w).run.2) = _
      rw [ih ans fuel (by omega)]
      rfl

private theorem slow_subset {w : World} {l r : List NativeTranscript.Observation}
    (inc : l ⊆ r) (bad : Slow l w) : Slow r w := by
  obtain ⟨k,n,seen,short⟩ := bad
  obtain ⟨obs,h,touch⟩ := List.any_eq_true.mp seen
  exact ⟨k,n,List.any_eq_true.mpr ⟨obs,inc h,touch⟩,short⟩

/-- Stop the analysis at the first unfinished tick. Each active tick reads at
most seventeen times its price, including its final attempted observation. -/
private def monitored {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (pre : Program (Deployment M))
    (a : Machine) (t : Tape) : ℕ → Program (Option (Deployment M × State))
  | 0 => bind pre fun d => .pure (some (d,initialise a.code a.privateData))
  | n+1 => bind (monitored bundle pre a t n) fun old => match old with
    | none => .pure none
    | some (d,s) => bind (NativeProgramPrefix.take (17*tickPrice a d s) (advanceProgram bundle d a t s)) fun result =>
      .pure (match result with | .inl _ => none | .inr next => some (d,next))

variable {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)

include profile single batch small

private theorem unfinished_slow (e : Tape × World) (s : State) :
    let pre := setup ctx key (decode initial)
    let d := (run pre e.2).run.1
    let prog := advanceProgram ctx.bundle d a e.1 s
    let fuel := 17*tickPrice a d s
    fuel < (run prog e.2).run.2.length → Slow ((run pre e.2).run.2++(runPrefix fuel prog e.2).run.2) e.2 := by
  intro pre d prog fuel long
  by_cases call : calls a s = true
  · let bytes := s.machine.tapes 0
    let wire := verifyProgram ctx.bundle d bytes
    have logs : (run prog e.2).run.2 = (run wire e.2).run.2 := by
      simp only [prog,advanceProgram,call,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,run,
        CanonicalTranscriptSampler.run_pure,List.append_nil,wire,bytes]
    have price : fuel = 17*(1+bytes.length) := by simp [fuel,tickPrice,call,bytes]
    rw [ReceiptProgramObservation.history,logs,←ReceiptProgramObservation.history]
    by_contra safe
    have bound := (fast_wire_prefix ctx key initial e.2 bytes fuel profile single batch small safe).1
    change (runPrefix fuel wire e.2).run.2.length ≤ 16*(1+bytes.length) at bound
    rw [ReceiptProgramObservation.history,List.length_take, Nat.min_eq_left (logs ▸ long).le,price] at bound
    omega
  · have short := PrivateCoinByteLogWork.tick_log_le_cost a.code d.publicData e.1 s e.2
    simp only [prog,advanceProgram,tickPrice,call,Bool.false_eq_true,ite_false,fuel] at long
    omega

private theorem monitored_trace (e : Tape × World) (n : ℕ) :
    let pre := setup ctx key (decode initial)
    let d := (run pre e.2).run.1
    let s := state ctx.bundle d a e n
    let out := (run (monitored ctx.bundle pre a e.1 n) e.2).run
    out.2.length ≤ 3438*s.work ∧
      ((out.1 = some (d,s) ∧ out.2 = history ctx.bundle pre a e n) ∨ (out.1 = none ∧ Slow out.2 e.2)) := by
  let pre := setup ctx key (decode initial)
  let d := (run pre e.2).run.1
  induction n with
  | zero =>
    have init := ConstructedGoldPbsExternalVerifier.installation_minimum a
    have size := ConstructedGoldPbsExternalSetup.setup_count ctx key (decode initial) e.2
    simp only [monitored,history,prefixProgram,state,OracleProgram.run_bind,ObservationReplay.run_bind,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by omega,Or.inl ⟨by trivial,by trivial⟩⟩
  | succ n ih =>
    let s := state ctx.bundle d a e n
    let next := state ctx.bundle d a e (n+1)
    let old := (run (monitored ctx.bundle pre a e.1 n) e.2).run
    let prog := advanceProgram ctx.bundle d a e.1 s
    let fuel := 17*tickPrice a d s
    let part := (runPrefix fuel prog e.2).run
    have price : next.work = s.work + tickPrice a d s := by
      change (advance ctx.bundle d a e s).work = _
      unfold advance tickPrice
      split
      · rfl
      · rw [PrivateCoinByteMachine.tick_work_eq]
    have advanceValue : (run prog e.2).run.1 = next := advanceProgram_value ctx.bundle d a e s
    have full : history ctx.bundle pre a e (n+1) = history ctx.bundle pre a e n ++ (run prog e.2).run.2 := by
      simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,prefix_value,run,
        CanonicalTranscriptSampler.run_pure,List.append_nil,prog,s,d]
    obtain ⟨cost,active | stopped⟩ := ih
    · change old.1 = some (d,s) ∧ old.2 = _ at active
      change old.2.length ≤ 3438*s.work at cost
      simp only [monitored,OracleProgram.run_bind,ObservationReplay.run_bind]
      change (old.2++(run (match old.1 with | none => _ | some (dep,st) => _) e.2).run.2).length ≤ 3438*next.work ∧ _
      rw [active.1]
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,NativeProgramPrefix.take_run,run,
        CanonicalTranscriptSampler.run_pure,List.append_nil]
      change (old.2++part.2).length ≤ 3438*next.work ∧
        (((match part.1 with | .inl _ => none | .inr x => some (d,x)) = some (d,next) ∧
          old.2++part.2 = _) ∨ ((match part.1 with | .inl _ => none | .inr x => some (d,x)) = none ∧ Slow (old.2++part.2) e.2))
      have length : part.2.length = min fuel (run prog e.2).run.2.length := by
        rw [show part.2 = _ from ReceiptProgramObservation.history prog e.2 fuel,List.length_take]
      constructor
      · rw [List.length_append,price,length]
        dsimp only [fuel]
        omega
      · by_cases short : (run prog e.2).run.2.length ≤ fuel
        · have eq := prefix_finished prog e.2 fuel short
          change part = _ at eq
          rw [eq,advanceValue,active.2,full]
          exact Or.inl ⟨rfl,rfl⟩
        · have bad := unfinished_slow ctx key initial a profile single batch small e s (Nat.lt_of_not_ge short)
          have inclusion := setup_subset_history ctx.bundle pre a e n
          rw [←active.2] at inclusion
          have slow : Slow (old.2++part.2) e.2 := slow_subset (by intro x hx; rcases List.mem_append.mp hx with h | h; exact List.mem_append_left _ (inclusion h); exact List.mem_append_right _ h) bad
          cases h : part.1 with
          | inl => exact Or.inr ⟨rfl,slow⟩
          | inr value =>
            have same := congrArg (fun p => (run p e.2).run.2) (NativeProgramPrefix.take_resume fuel prog)
            rw [OracleProgram.run_bind,ObservationReplay.run_bind,NativeProgramPrefix.take_run] at same
            change part.2++(run (NativeProgramPrefix.resume part.1) e.2).run.2 = _ at same
            rw [h] at same
            change part.2++[] = _ at same
            rw [List.append_nil] at same
            have len := congrArg List.length same
            omega
    · change old.1 = none ∧ Slow old.2 e.2 at stopped
      change old.2.length ≤ 3438*s.work at cost
      simp only [monitored,OracleProgram.run_bind,ObservationReplay.run_bind]
      change (old.2++(run (match old.1 with | none => _ | some (dep,st) => _) e.2).run.2).length ≤ 3438*next.work ∧ _
      rw [stopped.1]
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨by omega,Or.inr ⟨by trivial,stopped.2⟩⟩

set_option maxHeartbeats 900000 in
/-- Probability that any adaptive request or caller tick ever exposes a slow
stream. The price is the expected work of the original caller through its
entire lifetime, even when replies are reused on later submissions. -/
theorem lifetime_retry_paid (coins : Measure Tape) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | ∃ n, Slow (history ctx.bundle pre a e n) e.2} ≤
      (3438/(2 : ENNReal)^247) * expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let fail := fun n => {e : Tape × World | Slow (history ctx.bundle pre a e n) e.2}
  have grow : Monotone fail := by
    apply monotone_nat_of_le_succ
    intro n e bad
    change Slow (history ctx.bundle pre a e (n+1)) e.2
    simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact slow_append bad _
  rw [show {e | ∃ n, Slow (history ctx.bundle pre a e n) e.2} = ⋃ n, fail n by ext; simp [fail],grow.measure_iUnion]
  apply iSup_le
  intro n
  let work := fun (e : Tape × World) => ((state ctx.bundle (run pre e.2).run.1 a e n).work : ENNReal)
  let prog := fun t => prefixProgram ctx.bundle pre a t n
  have replay := fun t => OracleProgram.run_replay (prog t)
  have finite := prefix_finite ctx.bundle pre a n
  have hm : MeasurableSet (fail n) := by
    rw [show fail n = ⋃ k : InputIndexedOracle.Input, ⋃ m : ℕ,
      {e | CausalStreamExposure.seen (history ctx.bundle pre a e n) k = true} ∩
      {e : Tape × World | NativeFieldFuelLimit.acceptedTrials NativeFields.goldilocksModulus e.2 k 0 (attempts m) < m} by
        ext; simp [fail,Slow]]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m =>
      (PrivateCoinScores.event_measurable replay finite (fun pair => CausalStreamExposure.seen pair.2 k = true)).inter
        (measurable_snd (measure_windows m k))
  have sm : Measurable work := by
    have score := PrivateCoinScores.score_measurable replay finite (fun pair => (pair.1.2.work : ENNReal))
    simpa only [prog,prefix_value] using score
  have onTape (t : Tape) : law (Prod.mk t ⁻¹' fail n) ≤ (3438/(2 : ENNReal)^247)*∫⁻ w, work (t,w) ∂law := by
    let cut := monitored ctx.bundle pre a t n
    have inc : Prod.mk t ⁻¹' fail n ⊆ {w | Slow (run cut w).run.2 w} := by
      intro w bad
      obtain ⟨_,active | stopped⟩ := monitored_trace ctx key initial a profile single batch small (t,w) n
      · change Slow (history ctx.bundle pre a (t,w) n) w at bad
        change Slow (run cut w).run.2 w
        rw [show (run cut w).run.2 = _ from active.2]
        exact bad
      · exact stopped.2
    have charge (w : World) : ((run cut w).run.2.length : ENNReal) ≤ 3438 * work (t,w) := by
      change ((run cut w).run.2.length : ENNReal) ≤ 3438 * ((state ctx.bundle (run pre w).run.1 a (t,w) n).work : ENNReal)
      have h : (run cut w).run.2.length ≤ 3438*(state ctx.bundle (run pre w).run.1 a (t,w) n).work :=
        (monitored_trace ctx key initial a profile single batch small (t,w) n).1
      exact_mod_cast h
    calc
      law (Prod.mk t ⁻¹' fail n) ≤ law {w | Slow (run cut w).run.2 w} := measure_mono inc
      _ ≤ (1/(2 : ENNReal)^247)*∫⁻ w, ((run cut w).run.2.length : ENNReal) ∂law := program_retry_risk cut
      _ ≤ (1/(2 : ENNReal)^247)*∫⁻ w, 3438*work (t,w) ∂law := mul_le_mul' le_rfl (lintegral_mono charge)
      _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num : (3438 : ENNReal) ≠ ⊤),←mul_assoc,one_div,div_eq_mul_inv,mul_comm _ (3438 : ENNReal)]
  calc
    μ (fail n) ≤ (3438/(2 : ENNReal)^247)*∫⁻ e, work e ∂μ := by
      change (coins.prod law) (fail n) ≤ (3438/(2 : ENNReal)^247)*∫⁻ e, work e ∂(coins.prod law)
      rw [Measure.prod_apply hm,lintegral_prod _ sm.aemeasurable,←lintegral_const_mul' _ _ (by finiteness : 3438/(2 : ENNReal)^247 ≠ ⊤)]
      exact lintegral_mono onTape
    _ ≤ (3438/(2 : ENNReal)^247)*expectedServiceWork ctx.bundle pre a μ := by
      apply mul_le_mul' le_rfl
      exact lintegral_mono (fun e => le_iSup (fun j => ((state ctx.bundle (run pre e.2).run.1 a e j).work : ENNReal)) n)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
