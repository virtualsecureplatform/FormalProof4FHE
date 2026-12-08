module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalColumnLifetime
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open NativeTranscript (Observation)
open MeasureTheory
noncomputable section

variable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)

theorem primitive_finite (n fuel : ℕ) :
    PrivateCoinMachine.FiniteResult (fun t => primitivePrefix bundle setup a t n fuel) := by
  apply PrivateCoinMachine.bind_finiteResult (prefix_finite bundle setup a n)
  rintro ⟨d,s⟩ t w
  refine ⟨s.cursor+1,?_⟩
  intro other same
  have key := same ⟨s.cursor,Nat.lt_succ_self _⟩
  have eqn : advanceProgram bundle d a other s = advanceProgram bundle d a t s := by
    unfold advanceProgram
    split
    · rfl
    · unfold PrivateCoinByteMachine.tick
      cases s.machine.stopped with
      | some stop => rfl
      | none =>
        cases a.code[s.machine.pc]? with
        | none => rfl
        | some instr => cases instr <;> simp only [key]
  change (OracleProgram.runPrefix fuel (advanceProgram bundle d a other s) w).run = _
  rw [eqn]

variable {Symbol : Type} [DecidableEq Symbol]
private def missProgram (choose : ExternalPacket → Option (ColumnOpportunity Symbol)) (p : ExternalPacket) : Program Bool := by
  classical
  exact match choose p with
    | none => .pure false
    | some c =>
      if ¬c.Eligible ∨ CausalStreamExposure.seen p.2 (NativePrequeryIndexLaw.requestInput c.transcript c.label c.domain c.count) = true
      then .pure false
      else OracleProgram.bind (NativeIndexRequest.request c.transcript c.label c.domain c.count) fun result =>
        .pure (decide (((result.bind (fun r => NativeGoldPcsDraws.typed (NativeBrakedownCalibration.height .goldilocks c.role)
          c.count.val r.draws)).elim False (fun draw => ∀ _ : Unit, ColumnOpening.Agrees (fun i => c.raw i.val) (fun i => c.claimed i.val) draw))))

private theorem missProgram_value (choose : ExternalPacket → Option (ColumnOpportunity Symbol)) (p : ExternalPacket) (w : World) :
    (run (missProgram choose p) w).run.1 = true ↔ selectedMiss choose p w := by
  classical
  cases h : choose p with
  | none => simp [missProgram,h,run,selectedMiss]
  | some c =>
    by_cases eligible : c.Eligible <;> cases fresh : CausalStreamExposure.seen p.2 (NativePrequeryIndexLaw.requestInput c.transcript c.label c.domain c.count) <;>
      simp [missProgram,h,eligible,fresh,OracleProgram.run_bind,run,
        selectedMiss,columnMiss,NativeIndexFirstReadLaw.values]
    exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem selectedMiss_measurable (n fuel : ℕ) (choose : ExternalPacket → Option (ColumnOpportunity Symbol)) :
    MeasurableSet {e : Tape × World | selectedMiss choose (primitivePrefix bundle setup a e.1 n fuel e.2).run e.2} := by
  let past := fun t => primitivePrefix bundle setup a t n fuel
  let extn := fun t => OracleProgramHistory.extend (past t) (missProgram choose)
  have finite : PrivateCoinMachine.FiniteResult extn := by
    intro t w
    obtain ⟨k,fix⟩ := primitive_finite bundle setup a n fuel t w
    refine ⟨k,fun other same => ?_⟩
    simp only [extn,OracleProgramHistory.run_extend,past,fix other same]
  have h := PrivateCoinScores.event_measurable (fun t => OracleProgramHistory.replay
    (primitive_replay bundle setup a t n fuel) (missProgram choose)) finite (fun r => r.1.2 = true)
  simpa only [OracleProgramHistory.run_extend,missProgram_value] using h

theorem selected_columns_product (coins : Measure Tape) (n fuel : ℕ) (choose : ExternalPacket → Option (ColumnOpportunity Symbol)) :
    let packet := fun e : Tape × World => (primitivePrefix bundle setup a e.1 n fuel e.2).run
    (coins.prod law) {e | selectedMiss choose (packet e) e.2} ≤
      (1/(2 : ENNReal)^141) * (coins.prod law) {e | (choose (packet e)).isSome} := by
  intro packet
  have sel := PrivateCoinScores.event_measurable (fun t => primitive_replay bundle setup a t n fuel)
    (primitive_finite bundle setup a n fuel) (fun p => (choose p).isSome = true)
  rw [Measure.prod_apply (selectedMiss_measurable bundle setup a n fuel choose),Measure.prod_apply sel]
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (fun t => selected_columns_bound bundle setup a t n fuel choose)

theorem selected_columns_product_lifetime (coins : Measure Tape) (tick fuel : ℕ → ℕ)
    (choose : ℕ → ExternalPacket → Option (ColumnOpportunity Symbol)) :
    let packet := fun i (e : Tape × World) => (primitivePrefix bundle setup a e.1 (tick i) (fuel i) e.2).run
    (coins.prod law) {e | ∃ i, selectedMiss (choose i) (packet i e) e.2} ≤
      (1/(2 : ENNReal)^141) * ∑' i, (coins.prod law) {e | (choose i (packet i e)).isSome} := by
  intro packet
  rw [show {e | ∃ i, selectedMiss (choose i) (packet i e) e.2} =
    ⋃ i, {e | selectedMiss (choose i) (packet i e) e.2} by ext; simp]
  apply (measure_iUnion_le _).trans
  rw [←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => selected_columns_product bundle setup a coins (tick i) (fuel i) (choose i))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
