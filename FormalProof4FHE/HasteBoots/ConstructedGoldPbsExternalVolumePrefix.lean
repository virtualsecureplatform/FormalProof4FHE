module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryLifetime
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open OracleProgram (Program run)
open InputIndexedOracle (World)
open NativeTranscript (Observation)
noncomputable section

/-- A causal budget for a native program. Every operation's input length is
known before the oracle is queried. An exhausted budget returns no result. -/
def volumePrefix {A : Type} : Program A → ℕ → Program (Option A)
  | .pure x, _ => .pure (some x)
  | .start k next, budget => if 1+k.length ≤ budget then
      .start k (volumePrefix next (budget-(1+k.length))) else .pure none
  | .read k off count next, budget => if 1+k.length ≤ budget then
      .read k off count (fun x => volumePrefix (next x) (budget-(1+k.length))) else .pure none
  | .hash k next, budget => if 1+k.length ≤ budget then
      .hash k (fun x => volumePrefix (next x) (budget-(1+k.length))) else .pure none

private theorem volume_cons (e : Observation) (l : List Observation) :
    observationWork (e::l) = 1+(NativeParentLedgerPools.inputOf e).length+observationWork l := by
  simp only [observationWork,ClosedByteMachineRootBudget.inputWork,List.length_cons,List.map_cons,List.sum_cons]
  omega

private theorem volume_nil : observationWork [] = 0 := rfl

/-- The monitor funds every observed byte. A run within budget gives exactly
the original return value and the original log. Any returned value certifies
that both coincide even on worlds with arbitrarily long streams. -/
theorem volumePrefix_spec {A : Type} (p : Program A) (w : World) (budget : ℕ) :
    let actual := (run p w).run
    let cut := (run (volumePrefix p budget) w).run
    observationWork cut.2 ≤ budget ∧
      (observationWork actual.2 ≤ budget → cut = (some actual.1,actual.2)) ∧
      (cut.1.isSome → cut = (some actual.1,actual.2)) := by
  induction p generalizing budget with
  | pure x => exact ⟨Nat.zero_le _,fun _ => rfl,fun _ => rfl⟩
  | start k next ih =>
    have choice := ih (budget-(1+k.length))
    by_cases pay : 1+k.length ≤ budget
    · simp only [volumePrefix,pay,ite_true,run,ObservationReplay.run_bind,ObservationReplay.start,WriterT.run_mk,
        List.singleton_append,volume_cons,NativeParentLedgerPools.inputOf] at ⊢
      obtain ⟨cost,within,finished⟩ := choice
      exact ⟨by omega,fun h => by rw [within (by omega)],fun h => by rw [finished h]⟩
    · simp only [volumePrefix,pay,ite_false,run,ObservationReplay.run_bind,ObservationReplay.start,WriterT.run_mk,
        List.singleton_append,volume_cons,NativeParentLedgerPools.inputOf,CanonicalTranscriptSampler.run_pure,
        volume_nil,Nat.zero_le,Option.isSome_none,Bool.false_eq_true,false_implies,true_and,and_true]
      omega
  | read k off count next ih =>
    have choice := ih (InputIndexedOracle.bytes w k off count) (budget-(1+k.length))
    by_cases pay : 1+k.length ≤ budget
    · simp only [volumePrefix,pay,ite_true,run,ObservationReplay.run_bind,ObservationReplay.read,WriterT.run_mk,
        List.singleton_append,volume_cons,NativeParentLedgerPools.inputOf] at ⊢
      obtain ⟨cost,within,finished⟩ := choice
      exact ⟨by omega,fun h => by rw [within (by omega)],fun h => by rw [finished h]⟩
    · simp only [volumePrefix,pay,ite_false,run,ObservationReplay.run_bind,ObservationReplay.read,WriterT.run_mk,
        List.singleton_append,volume_cons,NativeParentLedgerPools.inputOf,CanonicalTranscriptSampler.run_pure,
        volume_nil,Nat.zero_le,Option.isSome_none,Bool.false_eq_true,false_implies,true_and,and_true]
      omega
  | hash k next ih =>
    have choice := ih (InputIndexedOracle.sha512 w k) (budget-(1+k.length))
    by_cases pay : 1+k.length ≤ budget
    · simp only [volumePrefix,pay,ite_true,run,ObservationReplay.run_bind,ObservationReplay.hash,WriterT.run_mk,
        List.singleton_append,volume_cons,NativeParentLedgerPools.inputOf] at ⊢
      obtain ⟨cost,within,finished⟩ := choice
      exact ⟨by omega,fun h => by rw [within (by omega)],fun h => by rw [finished h]⟩
    · simp only [volumePrefix,pay,ite_false,run,ObservationReplay.run_bind,ObservationReplay.hash,WriterT.run_mk,
        List.singleton_append,volume_cons,NativeParentLedgerPools.inputOf,CanonicalTranscriptSampler.run_pure,
        volume_nil,Nat.zero_le,Option.isSome_none,Bool.false_eq_true,false_implies,true_and,and_true]
      omega

open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open PrivateCoinByteMachine (State initialise)
open PrivateCoinReplay (Tape)
open OracleProgram (bind)

private def volumeHistory {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (pre : Program (Deployment M))
    (a : Machine) (t : Tape) : ℕ → Program (Option (Deployment M × State))
  | 0 => bind pre fun d => .pure (some (d,initialise a.code a.privateData))
  | n+1 => bind (volumeHistory bundle pre a t n) fun old => match old with
    | none => .pure none
    | some (d,s) => bind (volumePrefix (advanceProgram bundle d a t s) (112000000*tickPrice a d s)) fun result =>
      .pure (result.map fun next => (d,next))

variable {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
include profile single batch small

private theorem clean_tick (e : Tape × World) (s : State) :
    let pre := setup ctx key (decode initial)
    let d := (run pre e.2).run.1
    let prog := advanceProgram ctx.bundle d a e.1 s
    ¬Slow ((run pre e.2).run.2++(run prog e.2).run.2) e.2 →
      observationWork (run prog e.2).run.2 ≤ 112000000*tickPrice a d s := by
  intro pre d prog safe
  by_cases send : calls a s = true
  · simp only [prog,advanceProgram,tickPrice,send,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil] at safe ⊢
    have fast : ¬Slow (wireLog ctx key initial e.2 (s.machine.tapes 0)) e.2 :=
      ConstructedGoldPbsExternalOpeningCost.safe_of_subset safe (List.subset_append_right ..)
    exact (wire_work_through_extraction ctx key initial e.2 (s.machine.tapes 0) (calibrated_stage_quota _ profile .coefficients)
      (calibrated_stage_quota _ profile .helper) (calibrated_stage_quota _ profile .finalInput)
      (calibrated_stage_quota _ profile .finalHelper) single batch (bounded_lookup_remainder_empty ctx key initial e.2 (s.machine.tapes 0) small) fast).2
  · simp only [prog,advanceProgram,tickPrice,send,Bool.false_eq_true,ite_false,observationWork]
    have bytes := PrivateCoinByteRootBudget.tick_inputWork_le a.code d.publicData e.1 s e.2
    have count := PrivateCoinByteLogWork.tick_log_le_cost a.code d.publicData e.1 s e.2
    omega

/-- The monitored history is priced on every world. If it stops, some stream
in the original history already violates the field-sampling allowance. -/
private theorem volumeHistory_spec (e : Tape × World) (n : ℕ) :
    let pre := setup ctx key (decode initial)
    let d := (run pre e.2).run.1
    let s := state ctx.bundle d a e n
    let log := history ctx.bundle pre a e n
    let out := (run (volumeHistory ctx.bundle pre a e.1 n) e.2).run
    observationWork out.2 ≤ 2^28*s.work ∧
      ((out.1 = some (d,s) ∧ out.2 = log) ∨ (out.1 = none ∧ Slow log e.2)) := by
  let pre := setup ctx key (decode initial)
  let d := (run pre e.2).run.1
  induction n with
  | zero =>
    simp only [volumeHistory,history,prefixProgram,state,OracleProgram.run_bind,ObservationReplay.run_bind,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨setup_volume_paid ctx key (decode initial) a e.2,Or.inl ⟨by trivial,by trivial⟩⟩
  | succ n ih =>
    let s := state ctx.bundle d a e n
    let next := state ctx.bundle d a e (n+1)
    let old := (run (volumeHistory ctx.bundle pre a e.1 n) e.2).run
    let prog := advanceProgram ctx.bundle d a e.1 s
    let budget := 112000000*tickPrice a d s
    let part := (run (volumePrefix prog budget) e.2).run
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
      change observationWork old.2 ≤ 2^28*s.work at cost
      simp only [volumeHistory,OracleProgram.run_bind,ObservationReplay.run_bind]
      change observationWork (old.2++(run (match old.1 with | none => _ | some (dep,st) => _) e.2).run.2) ≤ 2^28*next.work ∧ _
      rw [active.1]
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      change observationWork (old.2++part.2) ≤ 2^28*next.work ∧
        ((part.1.map (fun x => (d,x)) = some (d,next) ∧ old.2++part.2 = _) ∨
          (part.1.map (fun x => (d,x)) = none ∧ Slow _ e.2))
      have spec := volumePrefix_spec prog e.2 budget
      change observationWork part.2 ≤ budget ∧ _ at spec
      constructor
      · rw [ConstructedGoldPbsExternalRadixCost.join,price]
        have size : observationWork part.2 ≤ 112000000*tickPrice a d s := spec.1
        omega
      · cases result : part.1 with
        | some val =>
          have eq := spec.2.2 (show part.1.isSome by rw [result]; rfl)
          change part = _ at eq
          rw [eq,advanceValue] at result ⊢
          exact Or.inl ⟨by simp_all,by rw [active.2,full]⟩
        | none =>
          refine Or.inr ⟨rfl,?_⟩
          by_contra safe
          have localSafe : ¬Slow ((run pre e.2).run.2++(run prog e.2).run.2) e.2 := by
            intro bad; apply safe; rw [full]
            obtain ⟨k,m,seen,short⟩ := bad
            obtain ⟨obs,h,touch⟩ := List.any_eq_true.mp seen
            refine ⟨k,m,List.any_eq_true.mpr ⟨obs,?_,touch⟩,short⟩
            exact List.mem_append.mpr ((List.mem_append.mp h).imp_left (fun hx => setup_subset_history ctx.bundle pre a e n hx))
          have eq := spec.2.1 (clean_tick ctx key initial a profile single batch small e s localSafe)
          change part = _ at eq
          rw [eq] at result
          contradiction
    · change old.1 = none ∧ Slow (history ctx.bundle pre a e n) e.2 at stopped
      change observationWork old.2 ≤ 2^28*s.work at cost
      simp only [volumeHistory,OracleProgram.run_bind,ObservationReplay.run_bind]
      change observationWork (old.2++(run (match old.1 with | none => _ | some (dep,st) => _) e.2).run.2) ≤ 2^28*next.work ∧ _
      rw [stopped.1]
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      refine ⟨by omega,Or.inr ⟨by trivial,?_⟩⟩
      rw [full]
      obtain ⟨k,m,seen,short⟩ := stopped.2
      exact ⟨k,m,by rw [CausalStreamCoverage.seen_append,seen]; rfl,short⟩

open MeasureTheory
open InputIndexedOracle (law)

/-- Lift a volume-priced trace event to attacker work on fast histories.
The event can depend on the entire oracle world. Persistence is needed only
on the retained histories and no measurability assumption on them is used. -/
theorem clean_volume_risk_on (coins : Measure Tape) (keep : Tape × World → Prop)
    (event : List Observation → World → Prop) (rate : ENNReal)
    (clean : ∀ e, keep e → ∀ n, ¬Slow (history ctx.bundle (setup ctx key (decode initial)) a e n) e.2)
    (continued : ∀ e n, keep e → event (history ctx.bundle (setup ctx key (decode initial)) a e n) e.2 →
      event (history ctx.bundle (setup ctx key (decode initial)) a e (n+1)) e.2)
    (bounded : ∀ p : Program (Option (Deployment M × State)),
      law {w | event (run p w).run.2 w} ≤ rate*∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | keep e ∧ ∃ n, event (history ctx.bundle pre a e n) e.2} ≤
      (rate*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let prog := fun t n => prefixProgram ctx.bundle pre a t n
  let fail := fun n => {e | keep e ∧ event (history ctx.bundle pre a e n) e.2}
  have grow : Monotone fail := by
    apply monotone_nat_of_le_succ
    intro n e h
    exact ⟨h.1,continued e n h.1 h.2⟩
  rw [show {e | keep e ∧ ∃ n, event (history ctx.bundle pre a e n) e.2} = ⋃ n, fail n by
    ext; simp [fail,exists_and_left],grow.measure_iUnion]
  apply iSup_le
  intro n
  let work := fun (e : Tape × World) => ((state ctx.bundle (run pre e.2).run.1 a e n).work : ENNReal)
  have measured : Measurable work := by
    have score := PrivateCoinScores.score_measurable (fun t => OracleProgram.run_replay (prog t n))
      (prefix_finite ctx.bundle pre a n) (fun pair => (pair.1.2.work : ENNReal))
    simpa only [prog,prefix_value] using score
  let slice := fun vals => {w | let log := (run (prog (PrivateCoinProgramPrefix.restore n vals) n) w).run.2
    ¬Slow log w ∧ event log w}
  have sectionBound (t : Tape) : law (slice (PrivateCoinProgramPrefix.select n t)) ≤
      (rate*2^28)*∫⁻ w, work (t,w) ∂law := by
    let cut := volumeHistory ctx.bundle pre a t n
    have incl : slice (PrivateCoinProgramPrefix.select n t) ⊆ {w | event (run cut w).run.2 w} := by
      intro w h
      simp only [slice,prog,prefix_program_selected,Set.mem_ofPred_eq] at h
      obtain ⟨_,active | stopped⟩ := volumeHistory_spec ctx key initial a profile single batch small (t,w) n
      · change event (run cut w).run.2 w
        rw [show (run cut w).run.2 = _ from active.2]
        exact h.2
      · exact (h.1 stopped.2).elim
    have cost (w : World) : (observationWork (run cut w).run.2 : ENNReal) ≤ 2^28 * work (t,w) := by
      change _ ≤ (2 : ENNReal)^28*((state ctx.bundle (run pre w).run.1 a (t,w) n).work : ENNReal)
      have h : observationWork (run cut w).run.2 ≤ 2^28*(state ctx.bundle (run pre w).run.1 a (t,w) n).work :=
        (volumeHistory_spec ctx key initial a profile single batch small (t,w) n).1
      exact_mod_cast h
    calc
      _ ≤ law {w | event (run cut w).run.2 w} := measure_mono incl
      _ ≤ rate*∫⁻ w, (observationWork (run cut w).run.2 : ENNReal) ∂law := bounded cut
      _ ≤ rate*∫⁻ w, 2^28 * work (t,w) ∂law := mul_le_mul' le_rfl (lintegral_mono cost)
      _ = _ := by rw [lintegral_const_mul' _ _ (by finiteness : (2 : ENNReal)^28 ≠ ⊤),mul_assoc]
  have sub : fail n ⊆ {e : Tape × World | e.2 ∈ slice (PrivateCoinProgramPrefix.select n e.1)} := by
    intro e h
    simp only [slice,prog,prefix_program_selected,Set.mem_ofPred_eq]
    exact ⟨clean e h.1 n,h.2⟩
  apply ((measure_mono sub).trans (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable n) slice
    (fun t => (rate*2^28)*∫⁻ w, work (t,w) ∂law) sectionBound)).trans
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' measured),←lintegral_prod _ measured.aemeasurable]
  exact mul_le_mul' le_rfl (lintegral_mono (fun e => le_iSup (fun j => ((state ctx.bundle (run pre e.2).run.1 a e j).work : ENNReal)) n))

/-- Merkle root failures away from slow streams now charge caller work alone,
including setup, repeat submissions, and rejected calls. -/
theorem clean_root_risk (coins : Measure Tape) (dummy : NativeRootMessage.Digest) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | (∀ n, ¬Slow (history ctx.bundle pre a e n) e.2) ∧
      ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} ≤
      ((1/(2 : ENNReal)^159)*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  apply clean_volume_risk_on ctx key initial a profile single batch small coins _
    (fun log _ => NativeRootFamilyLifetime.Bad dummy log) _ (fun _ h => h) _ (fun p => program_root_risk p dummy)
  intro e n _ bad
  apply NativeRootFamilyAudit.bad_persistent dummy e.2 _ _
    ((OracleProgram.run_replay (prefixProgram ctx.bundle (setup ctx key (decode initial)) a e.1 (n+1))).truthful e.2) _ bad
  simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind]
  exact ⟨_,rfl⟩

/-- The original unbounded service pays for either a bad authenticated root
or a slow stream. The two terms charge disjoint classes of histories. -/
theorem root_or_retry_paid (coins : Measure Tape) (dummy : NativeRootMessage.Digest) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | (∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)) ∨
      ∃ n, Slow (history ctx.bundle pre a e n) e.2} ≤
      (1/(2 : ENNReal)^131 + 3438/2^247)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let retry := {e : Tape × World | ∃ n, Slow (history ctx.bundle pre a e n) e.2}
  let clean := {e : Tape × World | (∀ n, ¬Slow (history ctx.bundle pre a e n) e.2) ∧
    ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)}
  have inc : {e | (∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)) ∨ e ∈ retry} ⊆ clean ∪ retry := by
    intro e hit
    by_cases late : e ∈ retry
    · exact Or.inr late
    · exact Or.inl ⟨fun n fail => late ⟨n,fail⟩,hit.resolve_right late⟩
  apply ((measure_mono inc).trans (measure_union_le clean retry)).trans
  have roots := clean_root_risk ctx key initial a profile single batch small coins dummy
  have retries := ConstructedGoldPbsExternalRetryRisk.lifetime_retry_paid ctx key initial a profile single batch small coins
  apply (add_le_add roots retries).trans_eq
  rw [←add_mul]
  congr 2
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div,ENNReal.toReal_mul]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
