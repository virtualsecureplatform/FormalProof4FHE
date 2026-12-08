module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program)
open InputIndexedOracle (Input World)
open PrivateCoinByteMachine (State initialise tick)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run bind)
open MeasureTheory
noncomputable section

/-- The service invokes the verifier on the actual oracle. The caller receives
only its Boolean decision, including on a decode failure. -/
def verifyProgram {M : Type} (bundle : Bundle) (d : Deployment M) (bytes : Input) : Program Bool := by
  classical
  exact match d.decode bytes with
    | none => .pure false
    | some (ctx,mem) => bind (program ctx mem) (fun out => .pure (decide (ctx.bundle = bundle ∧
        ctx.repetitions.val = 1 ∧ ctx.switchingRepetitions.val = 1 ∧ ∃ prior reached work progress,
        out = .verification prior (.verification reached (.verification work (.done progress))))))

private theorem decide_same {p q : Prop} (dp : Decidable p) (dq : Decidable q) (same : p ↔ q) :
    @decide p dp = @decide q dq := by
  cases dp <;> cases dq <;> simp_all

theorem verifyProgram_value {M : Type} (bundle : Bundle) (d : Deployment M) (bytes : Input) (w : World) :
    (run (verifyProgram bundle d bytes) w).run.1 = response bundle d bytes w := by
  classical
  cases h : d.decode bytes with
  | none => simp only [verifyProgram,response,h,run,CanonicalTranscriptSampler.run_pure]
  | some req =>
    obtain ⟨ctx,mem⟩ := req
    simp only [verifyProgram,response,h,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure]
    exact decide_same _ _ Iff.rfl

def advanceProgram {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (t : Tape) (s : State) : Program State :=
  if calls a s then
    let bytes := s.machine.tapes 0
    bind (verifyProgram bundle d bytes) fun answer =>
      .pure ⟨ClosedByteMachine.setRegister (ClosedByteMachine.charge s.machine (1+bytes.length))
          0 (if answer then 1 else 0),s.cursor⟩
  else tick a.code d.publicData t s

theorem advanceProgram_value {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (e : Tape × World) (s : State) :
    (run (advanceProgram bundle d a e.1 s) e.2).run.1 = advance bundle d a e s := by
  unfold advanceProgram advance
  split
  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,verifyProgram_value]
  · rfl

theorem advance_finite {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (s : State) :
    PrivateCoinMachine.FiniteResult (fun t => run (advanceProgram bundle d a t s)) := by
  unfold advanceProgram
  split
  · exact fun _ _ => ⟨0,fun _ _ => rfl⟩
  · exact PrivateCoinByteMachine.tick_finiteResult _ _ _

/-- The finite experiment retains the honest setup output across adaptive calls. -/
def prefixProgram {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (t : Tape) :
    ℕ → Program (Deployment M × State)
  | 0 => bind setup fun d => .pure (d,initialise a.code a.privateData)
  | n+1 => bind (prefixProgram bundle setup a t n) fun (d,s) =>
      bind (advanceProgram bundle d a t s) fun next => .pure (d,next)

theorem prefix_finite {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (n : ℕ) :
    PrivateCoinMachine.FiniteResult (fun t => run (prefixProgram bundle setup a t n)) := by
  induction n with
  | zero => exact fun _ _ => ⟨0,fun _ _ => rfl⟩
  | succ n ih =>
    change PrivateCoinMachine.FiniteResult (fun t w => run (prefixProgram bundle setup a t (n+1)) w)
    simp only [prefixProgram,OracleProgram.run_bind]
    apply PrivateCoinMachine.bind_finiteResult ih
    rintro ⟨d,s⟩
    apply PrivateCoinMachine.bind_finiteResult (advance_finite bundle d a s)
    exact fun _ _ _ => ⟨0,fun _ _ => rfl⟩

theorem prefix_value {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (e : Tape × World) (n : ℕ) :
    (run (prefixProgram bundle setup a e.1 n) e.2).run.1 =
      ((run setup e.2).run.1,state bundle (run setup e.2).run.1 a e n) := by
  induction n with
  | zero => simp only [prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,WriterT.run_pure]; rfl
  | succ n ih =>
    simp only [prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,ih,run,WriterT.run_pure]
    rw [advanceProgram_value]; rfl

def sent {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (n : ℕ) : Set (Tape × World) :=
  {e | calls a (state bundle (run setup e.2).run.1 a e n) = true}

theorem sent_measurable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (n : ℕ) :
    MeasurableSet (sent bundle setup a n) := by
  have h := PrivateCoinScores.event_measurable (fun t => OracleProgram.run_replay (prefixProgram bundle setup a t n))
    (prefix_finite bundle setup a n) (fun r => calls a r.1.2 = true)
  simpa only [prefix_value,sent] using h

/-- Record a false acceptance on the current tick. This analysis flag is
never returned to the caller. -/
def badProgram {M : Type} (bundle : Bundle) (d : Deployment M) (a : Machine) (s : State) : Program Bool := by
  classical
  exact if calls a s then
    match d.decode (s.machine.tapes 0) with
    | some (ctx,_) => bind (verifyProgram bundle d (s.machine.tapes 0)) (fun accept =>
        .pure (accept && decide (ConstructedGoldPbsExperiment.claimedOutput ctx.statement ≠ (reference d ctx).output)))
    | none => .pure false
  else .pure false

theorem bad_measurable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine) (n : ℕ) :
    MeasurableSet {e | badAt bundle setup a e n} := by
  classical
  let p := fun t => bind (prefixProgram bundle setup a t n) fun (d,s) => badProgram bundle d a s
  have finite : PrivateCoinMachine.FiniteResult (fun t w => run (p t) w) := by
    simp only [p,OracleProgram.run_bind]
    apply PrivateCoinMachine.bind_finiteResult (prefix_finite bundle setup a n)
    exact fun _ _ _ => ⟨0,fun _ _ => rfl⟩
  have h := PrivateCoinScores.event_measurable (fun t => OracleProgram.run_replay (p t)) finite
    (fun r => r.1 = true)
  convert h using 1
  ext e
  symm
  simp only [p,Set.mem_ofPred_eq,OracleProgram.run_bind,ObservationReplay.run_bind,prefix_value,badAt]
  let d := (run setup e.2).run.1
  let s := state bundle d a e n
  change (run (badProgram bundle d a s) e.2).run.1 = true ↔ calls a s = true ∧
    ∃ ctx mem, d.decode (s.machine.tapes 0) = some (ctx,mem) ∧ passes bundle ctx mem e.2 ∧
      ConstructedGoldPbsExperiment.claimedOutput ctx.statement ≠ (reference d ctx).output
  by_cases send : calls a s = true
  · cases dec : d.decode (s.machine.tapes 0) with
    | none =>
      simp [badProgram,send,dec,run]
    | some pair =>
      obtain ⟨ctx,mem⟩ := pair
      simp only [badProgram,send,ite_true,dec,OracleProgram.run_bind,ObservationReplay.run_bind,run,
        CanonicalTranscriptSampler.run_pure,verifyProgram_value]
      simp [response,dec]
  · simp [badProgram,send,run]

def expectedServiceWork {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (μ : Measure (Tape × World)) : ENNReal :=
  ∫⁻ e, ⨆ n : ℕ, ((state bundle (run setup e.2).run.1 a e n).work : ENNReal) ∂μ

/-- Aggregate the cost of actual calls across the unbounded history. No
independence between the decisions or between setup and submissions is used. -/
theorem submissions_le {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (μ : Measure (Tape × World)) :
    ∑' n, μ (sent bundle setup a n) ≤ expectedServiceWork bundle setup a μ := by
  let f := fun n => (sent bundle setup a n).indicator (fun _ => (1 : ENNReal))
  have measurable (n) : Measurable (f n) := measurable_const.indicator (sent_measurable bundle setup a n)
  have value (n) : (∫⁻ e, f n e ∂μ) = μ (sent bundle setup a n) := by
    simp [f,lintegral_indicator (sent_measurable bundle setup a n)]
  simp_rw [←value]
  rw [←lintegral_tsum (fun n => (measurable n).aemeasurable)]
  apply lintegral_mono
  intro e
  change (∑' n, f n e) ≤ _
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  have count : ∑ i ∈ Finset.range n, f i e = (attempts bundle (run setup e.2).run.1 a e n : ENNReal) := by
    induction n with
    | zero => simp [attempts]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [attempts,Nat.cast_add]
      by_cases h : calls a (state bundle (run setup e.2).run.1 a e n) = true <;> simp [f,sent,h]
  rw [count]
  apply le_trans _ (le_iSup (fun k => ((state bundle (run setup e.2).run.1 a e k).work : ENNReal)) n)
  exact_mod_cast (Nat.le_trans (Nat.le_add_left _ _) (attempts_le_work bundle _ a e n))

/-- Sufficient submission-level soundness condition for this fresh-verifier
machine. The left side of the premise includes the adaptive history. -/
theorem risk_of_submission_rate {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (μ : Measure (Tape × World)) (rate : ENNReal)
    (perCall : ∀ n, μ {e | badAt bundle setup a e n} ≤ rate * μ (sent bundle setup a n)) :
    μ {e | ∃ n, badAt bundle setup a e n} ≤ rate * expectedServiceWork bundle setup a μ := by
  rw [show {e | ∃ n, badAt bundle setup a e n} = ⋃ n, {e | badAt bundle setup a e n} by ext; simp]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum perCall).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (submissions_le bundle setup a μ)

/-- The remaining per-call allowance once replayable forgeries have been
charged. The comparison machine and the fresh-verification bound are explicit
hypotheses, so this statement cannot certify a decoder or a deployment by itself. -/
theorem work_128_of_uncovered_rate {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
    (comparison : ConstructedGoldPbsMachineHistory.Adversary M) (auth : Authenticated setup)
    (cost : PrivateCoinByteWork.expectedWork comparison.coins comparison.code comparison.publicData comparison.privateData ≤
      expectedServiceWork bundle setup a (comparison.coins.prod InputIndexedOracle.law))
    (fresh : ∀ n, (2 : ENNReal)^128 * (comparison.coins.prod InputIndexedOracle.law)
        {e | uncoveredAt bundle setup a comparison e n} ≤
      (553/1024 : ENNReal) * (comparison.coins.prod InputIndexedOracle.law) (sent bundle setup a n)) :
    (2 : ENNReal)^128 * (comparison.coins.prod InputIndexedOracle.law) {e | ∃ n, badAt bundle setup a e n} ≤
      expectedServiceWork bundle setup a (comparison.coins.prod InputIndexedOracle.law) := by
  let μ := comparison.coins.prod InputIndexedOracle.law
  have cover : {e | ∃ n, uncoveredAt bundle setup a comparison e n} =
      ⋃ n, {e | uncoveredAt bundle setup a comparison e n} := by ext; simp
  have bound : (2 : ENNReal)^128 * μ {e | ∃ n, uncoveredAt bundle setup a comparison e n} ≤
      (553/1024 : ENNReal) * expectedServiceWork bundle setup a μ := by
    rw [cover]
    apply (mul_le_mul_of_nonneg_left (measure_iUnion_le _) (by positivity)).trans
    rw [←ENNReal.tsum_mul_left]
    apply (ENNReal.tsum_le_tsum fresh).trans
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (submissions_le bundle setup a μ)
  apply (external_risk bundle setup a comparison auth).trans
  apply (add_le_add (mul_le_mul' le_rfl cost) bound).trans
  rw [←add_mul]
  apply mul_le_of_le_one_left' _
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
