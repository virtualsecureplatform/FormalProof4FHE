module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionRisk
public import FormalProof4FHE.HasteBoots.OracleProgramMachine
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
open InputIndexedOracle (World Input)
open NativeTranscript (Observation)
open NativeFields (goldilocksModulus)
open CausalStreamExposure (seen)
open NativeFieldFuelLimit (acceptedTrials)
open OracleProgram (run runPrefix)
noncomputable section

/-- Keep every previously touched SHAKE stream and every SHA-512 coordinate.
Fill unread streams with zero bytes to extend a fast prefix to a fast world. -/
private def completeFast (log : List Observation) (w : World) : World
  | .inl (k,i) => if seen log k then w (.inl (k,i)) else 0
  | .inr c => w (.inr c)

private theorem all_fast (log : List Observation) (w : World) (safe : ¬Slow log w) (future : List Observation) :
    ¬Slow future (completeFast log w) := by
  rintro ⟨k,n,_,short⟩
  cases h : seen log k with
  | true =>
    have agree (off count : ℕ) : InputIndexedOracle.bytes (completeFast log w) k off count = InputIndexedOracle.bytes w k off count := by
      apply congrArg List.ofFn
      funext index
      change (if seen log k then _ else _) = _
      rw [h]; rfl
    apply safe ⟨k,n,h,?_⟩
    simpa only [acceptedTrials,agree] using short
  | false =>
    let width := CanonicalByteSampler.byteCount goldilocksModulus
    let raw := List.ofFn (fun _ : Fin width => (0 : InputIndexedOracle.Byte))
    have zero : CanonicalTranscriptSampler.candidate goldilocksModulus raw < goldilocksModulus := by decide +kernel
    have fresh (off : ℕ) : InputIndexedOracle.bytes (completeFast log w) k off width = raw := by
      apply congrArg List.ofFn
      funext index
      change (if seen log k then _ else _) = 0
      rw [h]; rfl
    let chunks := List.ofFn fun i : Fin (attempts n) => InputIndexedOracle.bytes (completeFast log w) k (0+i.val*width) width
    have all : chunks.filter (fun v => decide (CanonicalTranscriptSampler.candidate goldilocksModulus v < goldilocksModulus)) = chunks := by
      apply List.filter_eq_self.mpr
      intro v member
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      rw [fresh]; exact decide_eq_true zero
    change (chunks.filter _).length < n at short
    rw [all] at short
    have count : chunks.length = attempts n := List.length_ofFn
    rw [count] at short
    dsimp only [attempts] at short
    omega

private theorem agree_on (past log : List Observation) (w : World) (inc : past ⊆ log) :
    ∀ c ∈ ObservationReplay.footprint past, completeFast log w c = w c := by
  intro c member
  cases c with
  | inr => rfl
  | inl pair =>
    obtain ⟨k,i⟩ := pair
    have all : (.inl (k,i) : InputIndexedOracle.Coordinate) ∈ ObservationReplay.footprint log := by
      obtain ⟨e,inPast,coord⟩ := Finset.mem_biUnion.mp member
      exact Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr (inc (List.mem_toFinset.mp inPast)),coord⟩
    have touched : seen log k = true := by
      cases eq : seen log k with
      | false => exact (CausalStreamExposure.unseen_coordinates log k eq i all).elim
      | true => rfl
    simp only [completeFast,touched,↓reduceIte]

open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalVerifier

/-- Charge a prefix using only the streams already exposed by setup and that
prefix. The caller may choose both the request and the stopping index. -/
theorem fast_wire_prefix {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) (fuel : ℕ)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    let pre := setup ctx key (decode initial)
    let deployed := (run pre w).run
    let prog := verifyProgram ctx.bundle deployed.1 bytes
    let log := (runPrefix fuel prog w).run.2
    ¬Slow (deployed.2++log) w →
      log.length ≤ 16*(1+bytes.length) ∧ observationWork log ≤ 112000000*(1+bytes.length) := by
  intro pre deployed prog log safe
  let other := completeFast (deployed.2++log) w
  have setupReplay := ObservationReplay.replay_of_same (OracleProgram.run_replay pre) w other
    (agree_on deployed.2 _ w (List.subset_append_left ..))
  have prefixReplay := ObservationReplay.replay_of_same (OracleProgram.prefix_replay fuel prog) w other
    (agree_on log _ w (List.subset_append_right ..))
  have budget := wire_work_through_extraction ctx key initial other bytes (calibrated_stage_quota _ profile .coefficients)
    (calibrated_stage_quota _ profile .helper) (calibrated_stage_quota _ profile .finalInput) (calibrated_stage_quota _ profile .finalHelper)
    single batch (bounded_lookup_remainder_empty ctx key initial other bytes small) (all_fast _ w safe _)
  change (run pre other).run = deployed at setupReplay
  change (run (verifyProgram ctx.bundle (run pre other).run.1 bytes) other).run.2.length ≤ _ ∧
    observationWork (run (verifyProgram ctx.bundle (run pre other).run.1 bytes) other).run.2 ≤ _ at budget
  rw [setupReplay] at budget
  have inc := OracleProgramMachine.log_prefix_run fuel prog other
  rw [OracleProgramMachine.take_run,prefixReplay] at inc
  obtain ⟨tail,eq⟩ := inc
  change log++tail = (run prog other).run.2 at eq
  change (run prog other).run.2.length ≤ _ ∧ observationWork (run prog other).run.2 ≤ _ at budget
  rw [←eq,List.length_append,ConstructedGoldPbsExternalRadixCost.join] at budget
  exact ⟨by omega,by omega⟩

/-- A full verification that exposes a slow stream must already expose one
by the first observation beyond its ordinary wire allowance. -/
theorem first_slow_wire {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    let deployed := (run (setup ctx key (decode initial)) w).run
    let prog := verifyProgram ctx.bundle deployed.1 bytes
    let limit := 16*(1+bytes.length)+1
    Slow (deployed.2++(run prog w).run.2) w →
      Slow (deployed.2++(runPrefix limit prog w).run.2) w := by
  intro deployed prog limit bad
  by_contra safe
  have bound := (fast_wire_prefix ctx key initial w bytes limit profile single batch small safe).1
  change (runPrefix limit prog w).run.2.length ≤ 16*(1+bytes.length) at bound
  rw [ReceiptProgramObservation.history,List.length_take] at bound
  have enough : (run prog w).run.2.length ≤ limit := by dsimp only [limit] at *; omega
  apply safe
  simpa only [ReceiptProgramObservation.history,List.take_of_length_le enough] using bad

open OracleProgram (Program bind)
open MeasureTheory

/-- The caller may perform oracle queries to select its request. The first
slow-stream risk charges those queries, setup and the selected wire length. -/
theorem adaptive_request_retry_risk {M : Type} (ctx : Context M) (key : Key) (initial : M)
    (choose : Deployment M → Program Input)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    let pre := setup ctx key (decode initial)
    let d := fun w => (run pre w).run
    let req := fun w => (run (choose (d w).1) w).run
    let wire := fun w => verifyProgram ctx.bundle (d w).1 (req w).1
    InputIndexedOracle.law {w | Slow ((d w).2++((req w).2++(run (wire w) w).run.2)) w} ≤
      (1/(2 : ENNReal)^247) * ∫⁻ w, (((d w).2.length+(req w).2.length+
        (16*(1+(req w).1.length)+1) : ℕ) : ENNReal) ∂InputIndexedOracle.law := by
  intro pre d req wire
  let cut := bind pre fun dep => bind (choose dep) fun bytes =>
    NativeProgramPrefix.take (16*(1+bytes.length)+1) (verifyProgram ctx.bundle dep bytes)
  have trace (w : World) : (run cut w).run.2 = (d w).2++((req w).2++
      (runPrefix (16*(1+(req w).1.length)+1) (wire w) w).run.2) := by
    simp only [cut,d,req,wire,OracleProgram.run_bind,ObservationReplay.run_bind,NativeProgramPrefix.take_run]
  apply (measure_mono (t := {w | Slow (run cut w).run.2 w}) ?_).trans
    ((program_retry_risk cut).trans (mul_le_mul' le_rfl (lintegral_mono ?_)))
  · rintro w ⟨k,n,seen,short⟩
    rw [Set.mem_ofPred_eq,trace]
    by_cases prior : CausalStreamExposure.seen (req w).2 k = true
    · exact ⟨k,n,by simp only [CausalStreamCoverage.seen_append,prior,Bool.true_or,Bool.or_true],short⟩
    · have bad : Slow ((d w).2++(run (wire w) w).run.2) w :=
        ⟨k,n,by simpa [CausalStreamCoverage.seen_append,prior] using seen,short⟩
      obtain ⟨j,m,touched,less⟩ := first_slow_wire ctx key initial w (req w).1 profile single batch small bad
      refine ⟨j,m,?_,less⟩
      rw [CausalStreamCoverage.seen_append] at touched
      change (_ || _) = true at touched
      simp only [CausalStreamCoverage.seen_append,Bool.or_eq_true] at touched ⊢
      exact touched.imp_right Or.inr
  · intro w
    apply Nat.cast_le.mpr
    rw [trace,ReceiptProgramObservation.history,List.length_append,List.length_append,List.length_take]
    omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
