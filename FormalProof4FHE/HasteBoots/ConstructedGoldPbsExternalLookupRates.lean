module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupJobs
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRelationRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program bind run)
open MeasureTheory
noncomputable section

set_option exponentiation.threshold 1024 in
private theorem seed_order_risk {A : Type} (p : Program A) :
    law {w | SeedQuoteOrder.Bad OracleProgramMachine.step p w} ≤
      (1/(2 : ENNReal)^254) * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  let T : ℕ := 2^255
  let size := fun w => (observationWork (run p w).run.2 : ENNReal)
  have sm : Measurable size := OracleExecutionLaw.score_measurable (OracleProgram.run_replay p) (fun r => (observationWork r.2 : ENNReal))
  have sub : {w | SeedQuoteOrder.Bad OracleProgramMachine.step p w} ⊆ {w | (T : ENNReal) ≤ size w} ∪
      {w | SeedOrderRiskBudget.Low p T w} := by
    intro w bad
    by_cases high : (T : ENNReal) ≤ size w
    · exact Or.inl high
    obtain ⟨pos,h⟩ := (SeedOrderRiskBudget.bad_iff p w).mp bad
    have growing := OracleProgramMachine.log_prefix_run pos p w
    rw [OracleProgramMachine.take_run] at growing
    have small : observationWork (run p w).run.2 < T := Nat.cast_lt.mp (lt_of_not_ge high)
    exact Or.inr ⟨pos,(growing.length_le.trans (Nat.le_add_right _ _)).trans_lt small,h⟩
  have low : law {w | SeedOrderRiskBudget.Low p T w} ≤ SeedOrderRiskBudget.rate T * ∫⁻ w, size w ∂law := by
    apply (SeedOrderRiskBudget.low_bound p T).trans
    rw [←lintegral_const_mul _ sm]
    apply lintegral_mono
    intro w
    apply (SeedOrderRiskBudget.total_le_log p T w).trans
    rw [mul_comm]
    exact mul_le_mul' le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have high := meas_ge_le_lintegral_div (μ := law) sm.aemeasurable (by positivity : (T : ENNReal) ≠ 0) (ENNReal.natCast_ne_top T)
  apply (((measure_mono sub).trans (measure_union_le _ _)).trans (add_le_add high low)).trans
  rw [div_eq_mul_inv,mul_comm _ (T : ENNReal)⁻¹,←add_mul]
  apply mul_le_mul' _ le_rfl
  simp only [T,SeedOrderRiskBudget.rate,Nat.cast_pow,Nat.cast_ofNat]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_inv,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

def lookupChecks {A : Type} (p : Program A) (dummy : Digest) (w : World) : Prop :=
  SeedQuoteOrder.Bad OracleProgramMachine.step p w ∨ CanonicalSumLifetime.Event p dummy w ∨
    CanonicalScalarLifetime.Event p dummy w ∨ EqualityLifetime.Event p dummy w ∨ lookupDegreeCheck p (2^22) dummy w

theorem program_lookup_risk {A : Type} (p : Program A) (dummy : Digest) :
    law {w | lookupChecks p dummy w ∧ ¬GlobalReferenceBad.Bad p dummy w} ≤
      (1/(2 : ENNReal)^167) * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  let V := ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law
  let safe := fun w => ¬GlobalReferenceBad.Bad p dummy w
  have scalar : (∫⁻ w, ScalarLifetimeComposition.totalCharge p w ∂law) ≤ ScalarEquationWork.rate * V :=
    (lintegral_mono (ScalarEquationWork.charge_le_bytes p)).trans (selected_bytes_bound p _)
  have eqn : law {w | EqualityLifetime.Event p dummy w ∧ safe w} ≤ EqualityPositionKernel.rate * V := by
    apply (EqualityLifetime.safe_bound p dummy).trans
    simp_rw [EqualityLogWork.charge_eq]
    exact selected_bytes_bound p _
  have d := program_lookup_degree_risk p (2^22) dummy
  let U := {w | SeedQuoteOrder.Bad OracleProgramMachine.step p w} ∪ ({w | CanonicalSumLifetime.Event p dummy w ∧ safe w} ∪
    ({w | CanonicalScalarLifetime.Event p dummy w ∧ safe w} ∪ ({w | EqualityLifetime.Event p dummy w ∧ safe w} ∪
    {w | lookupDegreeCheck p (2^22) dummy w ∧ safe w})))
  have sub : {w | lookupChecks p dummy w ∧ safe w} ⊆ U := by
    rintro w ⟨seed | s | i | eqn | deg,good⟩
    · exact Or.inl seed
    · exact Or.inr (Or.inl ⟨s,good⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,good⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eqn,good⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨deg,good⟩)))
  have last := (measure_union_le _ _).trans (add_le_add eqn d)
  have ident := (measure_union_le _ _).trans (add_le_add ((CanonicalScalarLifetime.safe_bound p dummy).trans scalar) last)
  have sum := (measure_union_le _ _).trans (add_le_add ((CanonicalSumLifetime.safe_bound p dummy).trans scalar) ident)
  apply (((measure_mono sub).trans (measure_union_le _ _)).trans (add_le_add (seed_order_risk p) sum)).trans
  change 1/2^254*V + (ScalarEquationWork.rate*V + (ScalarEquationWork.rate*V + (EqualityPositionKernel.rate*V +
    (lookupDegreeRate (2^22)+lookupDegreeRate (2^22))*V))) ≤ 1/2^167*V
  rw [←add_mul,←add_mul,←add_mul,←add_mul]
  apply mul_le_mul' _ le_rfl
  unfold lookupDegreeRate ScalarEquationWork.rate EqualityPositionKernel.rate NativeFields.goldilocksModulus
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_one,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast,Nat.cast_pow]
  norm_num

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def lookupFailure (dummy : Digest) (e : Tape × World) : Prop :=
  (¬openingFailure ctx key decode a dummy e ∧ ¬extractionFailure ctx key decode a dummy e) ∧
    ∃ n, lookupChecks (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) dummy e.2

theorem external_lookup_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | lookupFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^167) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  let pre := setup ctx key decode
  let keep := fun e => ¬openingFailure ctx key decode a dummy e ∧ ¬extractionFailure ctx key decode a dummy e
  have safe (e : Tape × World) (n : ℕ) (h : keep e) : ¬GlobalReferenceBad.Bad (prefixProgram ctx.bundle pre a e.1 n) dummy e.2 := by
    rintro (root | other)
    · exact h.1 (Or.inl ⟨n,root⟩)
    · exact h.2 ⟨n,Or.inr (Or.inr (Or.inr other))⟩
  have sub : {e | lookupFailure ctx key decode a dummy e} ⊆
      {e | keep e ∧ ∃ n, lookupChecks (prefixProgram ctx.bundle pre a e.1 n) dummy e.2 ∧
        ¬GlobalReferenceBad.Bad (prefixProgram ctx.bundle pre a e.1 n) dummy e.2} := by
    rintro e ⟨good,n,hit⟩
    exact ⟨good,n,hit,safe e n good⟩
  apply (measure_mono sub).trans
  apply lifetime_program_risk_on ctx key decode a coins keep (fun p w => lookupChecks p dummy w ∧ ¬GlobalReferenceBad.Bad p dummy w)
    _ _ (fun p => program_lookup_risk p dummy)
  rintro e n good ⟨h,_⟩
  refine ⟨?_,safe e (n+1) good⟩
  rcases h with seed | sum | ident | eqn | degree
  · exact Or.inl (SeedOrderContinuation.bad _ _ _ seed)
  · exact Or.inr (Or.inl (CanonicalSumContinuation.lifetime_event _ dummy sum))
  · exact Or.inr (Or.inr (Or.inl (CanonicalCandidateContinuation.lifetime_event _ dummy ident)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (EqualityContinuation.lifetime_event _ dummy eqn))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (lookup_degree_continued _ _ _ dummy _ degree))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
