module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
public import FormalProof4FHE.HasteBoots.NativeFieldSuspensionRate
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
open NativeFields (goldilocksModulus)
open InputIndexedOracle (Input World law)
open NativeFieldFuelLimit (acceptedTrials suspensionRisk FirstReadSuspension)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

/-- Candidate budget for n field values on one reader, including its rejected words. -/
def attempts (n : ℕ) := n + (n+14)/15 + 8

theorem reject_word : RejectionSampling.reject (CanonicalByteSampler.accepted goldilocksModulus) ≤ 1/(2 : ENNReal)^32 := by
  rw [NativeFieldSuspensionRate.reject_eq _ (by decide +kernel)]
  have bits : CanonicalByteSampler.bits goldilocksModulus = 64 := by decide +kernel
  rw [bits]
  apply tsub_le_iff_right.mpr
  have number : (1 : NNReal) ≤ 1/2^32 + (goldilocksModulus : NNReal)/(2^64 : ℕ) := by
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num [goldilocksModulus]
  simpa only [ENNReal.coe_add,ENNReal.coe_one,ENNReal.coe_div (by norm_num : (2 : NNReal)^32 ≠ 0),
    ENNReal.coe_div (by norm_num : ((2^64 : ℕ) : NNReal) ≠ 0),ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_natCast] using
    ENNReal.coe_le_coe.mpr number

/-- The exponential tail is summable over all requested counts, including a
count chosen after inspecting the reader. -/
theorem window_bound (n : ℕ) :
    suspensionRisk goldilocksModulus (attempts n) n ≤ (1/(2 : ENNReal)^248)*(1/2)^n := by
  let extra := (n+14)/15+8
  have size : extra+n = attempts n := by dsimp [extra,attempts]; omega
  apply (NativeFieldSuspensionRate.suspensionRisk_le _ _ _ extra size.le).trans
  apply (mul_le_mul' le_rfl (pow_le_pow_left' reject_word extra)).trans
  have exponent : attempts n + (248+n) ≤ 32*extra := by dsimp [attempts,extra]; omega
  have compare : ((2 : ENNReal)^(32*extra))⁻¹ ≤ (2^(attempts n+(248+n)))⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right' (by norm_num) exponent)
  rw [one_div,←ENNReal.inv_pow,←pow_mul]
  apply (mul_le_mul' le_rfl compare).trans_eq
  rw [pow_add,ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),←mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp),one_mul,pow_add,ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),
    one_div,one_div]
  simp only [ENNReal.inv_pow]

/-- Some previously read stream has too few acceptable candidates in a
prefix for at least one vector size. Prior reads at any offset count. -/
def Slow (log : List NativeTranscript.Observation) (w : World) : Prop :=
  ∃ k n, CausalStreamExposure.seen log k = true ∧ acceptedTrials goldilocksModulus w k 0 (attempts n) < n

private theorem slow_append {log : List NativeTranscript.Observation} {w : World} (h : Slow log w)
    (tail : List NativeTranscript.Observation) : Slow (log++tail) w := by
  obtain ⟨k,n,seen,short⟩ := h
  exact ⟨k,n,by rw [CausalStreamCoverage.seen_append,seen]; rfl,short⟩

private theorem measure_windows (n : ℕ) (k : Input) :
    MeasurableSet {w | acceptedTrials goldilocksModulus w k 0 (attempts n) < n} := by
  let sample (w : World) (i : Fin (attempts n) × Fin (CanonicalByteSampler.byteCount goldilocksModulus)) :=
    w (.inl (k,0+i.1.val*CanonicalByteSampler.byteCount goldilocksModulus+i.2.val))
  have hm : Measurable sample := Measurable.of_eval (fun i => measurable_pi_apply _)
  exact hm (Set.to_countable {raw | ((List.ofFn fun i => List.ofFn fun j => raw (i,j)).filter
    (fun bs => decide (CanonicalTranscriptSampler.candidate goldilocksModulus bs < goldilocksModulus))).length < n}).measurableSet

/-- Reusing a key on many requests or choosing the requested count adaptively
incurs one tail allowance per observed key, bounded here by log length. -/
theorem program_retry_risk {A : Type} (prog : Program A) :
    law {w | Slow (run prog w).run.2 w} ≤ (1/(2 : ENNReal)^247) * ∫⁻ w, ((run prog w).run.2.length : ENNReal) ∂law := by
  have cover : {w | Slow (run prog w).run.2 w} ⊆
      ⋃ n : ℕ, ⋃ i : ℕ, FirstReadSuspension prog goldilocksModulus (attempts n) n i := by
    rintro w ⟨k,n,seen,short⟩
    obtain ⟨i,_,selected,_⟩ := ProgramStreamReadCoverage.coverage prog w k seen
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨i,k,selected,short⟩⟩
  let W := ∫⁻ w, ((run prog w).run.2.length : ENNReal) ∂law
  have each (n : ℕ) : law (⋃ i, FirstReadSuspension prog goldilocksModulus (attempts n) n i) ≤
      ((1/(2 : ENNReal)^248)*(1/2)^n)*W := by
    apply (NativeFieldFuelLimit.firstReadSuspension_le prog _ _ _).trans
    rw [←lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono (fun w => (mul_le_mul' le_rfl (window_bound n)).trans_eq (mul_comm ..))
  apply ((measure_mono cover).trans (measure_iUnion_le _)).trans (ENNReal.tsum_le_tsum each)
    |>.trans_eq
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,one_div (2 : ENNReal),ENNReal.tsum_geometric_two]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div,ENNReal.toReal_mul]

open ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open PrivateCoinReplay (Tape)

/-- Lifetime risk of exceeding the rejection allowance on any read stream,
for any requested vector size and an unbounded adaptive external caller. -/
theorem external_retry_risk {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M))
    (a : Machine) (coins : Measure Tape) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, Slow (history ctx.bundle pre a e n) e.2} ≤
      (1/(2 : ENNReal)^247) * ∫⁻ e, observationCount ctx key decode a e ∂μ := by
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
  let prog := fun t => prefixProgram ctx.bundle pre a t n
  have replay := fun t => OracleProgram.run_replay (prog t)
  have finite := prefix_finite ctx.bundle pre a n
  have hm : MeasurableSet (fail n) := by
    rw [show fail n = ⋃ k : Input, ⋃ m : ℕ, {e | CausalStreamExposure.seen (history ctx.bundle pre a e n) k = true} ∩
        {e : Tape × World | acceptedTrials goldilocksModulus e.2 k 0 (attempts m) < m} by ext; simp [fail,Slow]]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m =>
      (PrivateCoinScores.event_measurable replay finite (fun pair => CausalStreamExposure.seen pair.2 k = true)).inter
        (measurable_snd (measure_windows m k))
  let cost := fun (e : Tape × World) => ((history ctx.bundle pre a e n).length : ENNReal)
  have sm : Measurable cost := PrivateCoinScores.score_measurable replay finite (fun pair => (pair.2.length : ENNReal))
  apply le_trans _ (mul_le_mul' (le_rfl : (1/(2 : ENNReal)^247) ≤ _) (lintegral_mono (fun e => le_iSup
    (fun j => ((history ctx.bundle pre a e j).length : ENNReal)) n)))
  change (coins.prod law) (fail n) ≤ (1/(2 : ENNReal)^247) * ∫⁻ e, cost e ∂(coins.prod law)
  rw [Measure.prod_apply hm,lintegral_prod _ sm.aemeasurable,←lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (fun t => program_retry_risk (prog t))

/-- Outside the lifetime event, any collector that started at offset zero
finishes within its own allowance. Extra fuel produces no additional draws. -/
theorem draws_le {log : List NativeTranscript.Observation} {w : World} (safe : ¬Slow log w)
    (phase : NativeTranscript.FieldPhase) (start : phase.consumed = [])
    (seen : CausalStreamExposure.seen log phase.pending.input = true) (fuel n : ℕ) :
    let initial := NativeFieldVector.initial phase n
    let out := NativeFieldVector.execute goldilocksModulus fuel initial w
    out.2.length ≤ attempts n ∧ (attempts n ≤ fuel → out.1.remaining = 0) := by
  intro initial out
  have sufficient : n ≤ acceptedTrials goldilocksModulus w phase.pending.input 0 (attempts n) := by
    by_contra! h
    exact safe ⟨_,n,seen,h⟩
  have remaining := NativeFieldFuelLimit.execute_remaining_eq goldilocksModulus (attempts n) initial w
  change _ = n - acceptedTrials goldilocksModulus w phase.pending.input phase.consumed.length (attempts n) at remaining
  rw [start,List.length_nil,Nat.sub_eq_zero_of_le sufficient] at remaining
  by_cases enough : attempts n ≤ fuel
  · obtain ⟨extra,h⟩ := Nat.exists_eq_add_of_le enough
    simp only [out,h,NativeFieldVector.execute_add,NativeFieldVector.execute_complete _ _ _ _ remaining,List.append_nil,remaining]
    exact ⟨(ConstructedGoldPbsExternalSamplingCost.collection_cost goldilocksModulus (attempts n) initial w).1,fun _ => True.intro⟩
  · exact ⟨(ConstructedGoldPbsExternalSamplingCost.collection_cost goldilocksModulus fuel initial w).1.trans (by omega),
      fun h => (enough h).elim⟩

/-- Oracle cost of a field phase outside the single service-wide exception.
The two receipt observations include every rejected candidate byte. -/
theorem field_budget {log : List NativeTranscript.Observation} {w : World} (safe : ¬Slow log w)
    (parent : NativeTranscript.Transcript) (label : Input) (n fuel : ℕ)
    (seen : CausalStreamExposure.seen log (NativeTranscript.beginField parent label goldilocksModulus n).run.1.pending.input = true) :
    let L := (NativeTranscript.beginField parent label goldilocksModulus n).run.1.pending.input.length
    let reads := (run (NativeFieldVector.request goldilocksModulus fuel parent label n) w).run.2
    reads.length ≤ attempts n+3 ∧ observationWork reads ≤
      (attempts n+1)*(1+L) + 2*(35+8*attempts n) := by
  intro L reads
  let s := NativeFieldVector.initial (NativeTranscript.beginField parent label goldilocksModulus n).run.1 n
  let out := NativeFieldVector.execute goldilocksModulus fuel s w
  have bounds := draws_le safe _ rfl seen fuel n
  change out.2.length ≤ attempts n ∧ _ at bounds
  have cost := ConstructedGoldPbsExternalSamplingCost.field_cost goldilocksModulus fuel parent label n w
  have bytes : CanonicalByteSampler.byteCount goldilocksModulus = 8 := by decide +kernel
  have dom : (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length = 34 := by decide +kernel
  change reads.length = 1+out.2.length+(if out.1.remaining = 0 then 2 else 0) ∧
    observationWork reads = (1+out.2.length)*(1+L) +
      (if out.1.remaining = 0 then 2*(1+((NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length+
        out.2.length*CanonicalByteSampler.byteCount goldilocksModulus)) else 0) at cost
  rw [bytes,dom] at cost
  have paid := Nat.mul_le_mul_right (1+L) (Nat.add_le_add_left bounds.1 1)
  rw [Nat.add_comm 1 (attempts n)] at paid
  by_cases done : out.1.remaining = 0 <;> simp only [done,ite_true,ite_false] at cost <;> constructor <;> omega

/-- A sampling segment of the single zerocheck machine has exactly the
collector's log, including the receipt on its final draw. Earlier ticks can
leave this segment at any candidate offset. -/
theorem sampling_segment (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance)
    (fuel : ℕ) (machine : NativeGoldSingleZeroVerifier.Machine) (req : NativeGoldPackedZeroVerifier.Request)
    (field : NativeFieldVector.State) (w : World) (active : machine.inner.control = .sampling req field)
    (pending : field.remaining ≠ 0) :
    let draws := (NativeFieldVector.execute goldilocksModulus fuel field w).2.length
    (NativeGoldSingleZeroVerifier.execute shape proof draws machine w).2 =
      (NativeFieldVector.driveExecute goldilocksModulus fuel field w).2 := by
  induction fuel generalizing machine field with
  | zero =>
    simp only [NativeFieldVector.driveExecute,NativeFieldVector.execute,List.length_nil,NativeGoldSingleZeroVerifier.execute,
      NativeFieldVector.finishExecute,pending,ite_false,List.nil_append]
  | succ fuel ih =>
    let next := NativeFieldVector.advance goldilocksModulus field (CanonicalTranscriptSampler.executePrefix goldilocksModulus 1 field.phase w).1
    let log := (CanonicalTranscriptSampler.executePrefix goldilocksModulus 1 field.phase w).2
    have trial : log.length = 1 := by rw [show log = _ from NativeFieldObservationScope.trial_log _ _ _]; rfl
    have splitDraw : NativeFieldVector.execute goldilocksModulus (fuel+1) field w =
        let tail := NativeFieldVector.execute goldilocksModulus fuel next w
        (tail.1,log++tail.2) := by simp only [NativeFieldVector.execute,pending,ite_false]; rfl
    have one : NativeFieldVector.driveExecute goldilocksModulus 1 field w =
        let done := NativeFieldVector.finishExecute w next
        (done.1,log++done.2) := by simp only [NativeFieldVector.driveExecute,NativeFieldVector.execute,pending,ite_false,List.append_nil]; rfl
    rw [splitDraw]
    simp only [List.length_append,trial,Nat.add_comm 1]
    rw [NativeGoldSingleZeroVerifier.execute]
    by_cases finish : next.remaining = 0
    · simp only [NativeFieldVector.driveExecute,splitDraw,NativeFieldVector.execute_complete _ _ _ _ finish,
        List.length_nil,NativeGoldSingleZeroVerifier.execute,NativeGoldSingleZeroVerifier.tickExecute,active,
        List.append_nil]
      exact congrArg Prod.snd one
    · let nextMachine := (NativeGoldSingleZeroVerifier.tickExecute shape proof machine w).1
      have status : nextMachine.inner.control = .sampling req next := by
        simp only [nextMachine,NativeGoldSingleZeroVerifier.tickExecute,active,one,NativeFieldVector.finishExecute,finish,ite_false,
          NativeGoldSingleZeroVerifier.afterField,NativeGoldPackedZeroVerifier.afterField]
      have emitted : (NativeGoldSingleZeroVerifier.tickExecute shape proof machine w).2 = log := by
        simp only [NativeGoldSingleZeroVerifier.tickExecute,active,one,NativeFieldVector.finishExecute,finish,ite_false,List.append_nil]
      rw [emitted,ih nextMachine next status finish]
      simp only [NativeFieldVector.driveExecute,splitDraw,List.append_assoc]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
