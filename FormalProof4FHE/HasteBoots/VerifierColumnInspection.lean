module
public import FormalProof4FHE.HasteBoots.LookupRequestPayloadSize
public import FormalProof4FHE.HasteBoots.NativeFinalPublicReconstruction
public import FormalProof4FHE.HasteBoots.SingleOpeningSelectedWord
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
public import FormalProof4FHE.HasteBoots.JointHashPrefix
public import FormalProof4FHE.HasteBoots.NativeFinalColumnWork
public import FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.VerifierColumnInspection
open InputIndexedOracle (World law)
open NativeGoldPcsExecution (Context)
open OracleProgram (Program run runPrefix)
open NativeFinalColumnWork (verifierColumnPositions IndexKeyBound)
open MeasureTheory
noncomputable section

private theorem transfer {A B : Type} {program : Program A} {next : A → Program B}
    {ctx : Context} {w v : World} {n : ℕ}
    (hit : n ∈ verifierColumnPositions program next ctx w)
    (handoff : (run program v).run = (run program w).run)
    (packet : (runPrefix n (OracleProgram.bind program next) v).run =
      (runPrefix n (OracleProgram.bind program next) w).run) :
    n ∈ verifierColumnPositions program next ctx v := by
  obtain ⟨bounds, chosen⟩ := Finset.mem_filter.mp hit
  obtain ⟨key, fresh, _, _⟩ := NativeFinalColumnWork.verifierColumnPositions_key program next ctx w hit
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ⟨handoff ▸ (Finset.mem_Ico.mp bounds).1, ?_⟩, ?_⟩
  · by_contra! after
    have absent := ProgramObservationClock.request_after_length (OracleProgram.bind program next) v n after
    rw [packet] at absent
    simp only [CausalStreamExposure.firstRead, absent] at fresh
    contradiction
  · simpa only [packet] using chosen

private theorem log_handoff {A B : Type} (program : Program A) (next : A → Program B) (w : World)
    (n : ℕ) (after : (run program w).run.2.length ≤ n) :
    (run program w).run.2.IsPrefix (runPrefix n (OracleProgram.bind program next) w).run.2 := by
  rw [ReceiptProgramObservation.history, OracleProgram.run_bind, ObservationReplay.run_bind]
  simp only [List.take_append, List.take_of_length_le after]
  exact List.prefix_append _ _

/-- The inspection returns the first eligible verifier packet, or the completed
packet on a run with no such request. -/
def position {A B : Type} (program : Program A) (next : A → Program B) (ctx : Context) (w : World) : ℕ :=
  let positions := verifierColumnPositions program next ctx w
  if h : positions.Nonempty then positions.min' h else (run (OracleProgram.bind program next) w).run.2.length

def inspect {A B : Type} (program : Program A) (next : A → Program B) (ctx : Context) (w : World) :=
  runPrefix (position program next ctx w) (OracleProgram.bind program next) w

theorem inspect_replay {A B : Type} (program : Program A) (next : A → Program B) (ctx : Context) :
    ObservationReplay.Replayable (inspect program next ctx) := by
  let combined := OracleProgram.bind program next
  let pos := position program next ctx
  let slots := verifierColumnPositions program next ctx
  constructor
  · intro w
    exact (OracleProgram.prefix_replay (pos w) combined).truthful w
  · intro w v agrees
    change ObservationReplay.Agrees v (runPrefix (pos w) combined w).run.2 at agrees
    have packets (m : ℕ) (hm : m ≤ pos w) : (runPrefix m combined v).run = (runPrefix m combined w).run := by
      apply (OracleProgram.prefix_replay m combined).replay w v
      have pre := OracleMachine.log_prefix OracleProgramMachine.step m (pos w) hm combined w
      simp only [OracleProgramMachine.take_run] at pre
      exact fun e he => agrees e (pre.sublist.subset he)
    have same : pos v = pos w := by
      by_cases yes : (slots w).Nonempty
      · have atW : pos w = (slots w).min' yes := dite_eq_left yes
        have hit : pos w ∈ slots w := atW ▸ Finset.min'_mem (slots w) yes
        have after := (Finset.mem_Ico.mp (Finset.mem_filter.mp hit).1).1
        have hlog := log_handoff program next w (pos w) after
        have handoff := (OracleProgram.run_replay program).replay w v (fun e he => agrees e (hlog.sublist.subset he))
        have hitV := transfer hit handoff (packets _ le_rfl)
        have yesV : (slots v).Nonempty := ⟨_, hitV⟩
        have atV : pos v = (slots v).min' yesV := dite_eq_left yesV
        have le : pos v ≤ pos w := atV ▸ Finset.min'_le _ _ hitV
        have minV : pos v ∈ slots v := atV ▸ Finset.min'_mem _ yesV
        have hitW := transfer minV handoff.symm (packets _ le).symm
        exact le_antisymm le (atW ▸ Finset.min'_le _ _ hitW)
      · have atW : pos w = (run combined w).run.2.length := dite_eq_right yes
        rw [atW, ProgramObservationClock.complete_length] at agrees
        have full := (OracleProgram.run_replay combined).replay w v agrees
        have pre := ProgramContinuationPrefix.log_prefix program next w
        have handoff := (OracleProgram.run_replay program).replay w v (fun e he => agrees e (pre.sublist.subset he))
        have noV : ¬ (slots v).Nonempty := by
          rintro ⟨m, hit⟩
          have member := (Finset.mem_Ico.mp (Finset.mem_filter.mp hit).1).2
          change m < (run combined v).run.2.length at member
          rw [full, ← atW] at member
          exact yes ⟨m, transfer hit handoff.symm (packets m member.le).symm⟩
        have atV : pos v = (run combined v).run.2.length := dite_eq_right noV
        rw [atV, full, atW]
    change (runPrefix (pos v) combined v).run = (runPrefix (pos w) combined w).run
    rw [same]
    exact packets _ le_rfl

theorem inspect_at {A B : Type} (program : Program A) (next : A → Program B) (ctx : Context)
    (w : World) (bounded : IndexKeyBound (next (run program w).run.1) w 1) {n : ℕ}
    (hit : n ∈ verifierColumnPositions program next ctx w) :
    inspect program next ctx w = runPrefix n (OracleProgram.bind program next) w := by
  let slots := verifierColumnPositions program next ctx w
  have present : slots.Nonempty := ⟨_, hit⟩
  have cap := NativeFinalColumnWork.verifierColumnPositions_le_index_budget program next ctx w 1 bounded
  have same := Finset.card_le_one.mp cap _ (Finset.min'_mem slots present) n hit
  unfold inspect position
  rw [dite_eq_left present, same]

open NativeFinalColumnOverlapLifetime (nativeDraw)

def TableConflict {A B F Row : Type} [Field F] {width : ℕ} (program : Program A) (next : A → Program B)
    (ctx : Context) (points : Fin 32 ↪ F) (w : World) : Prop :=
  ∃ n m k l, CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
    m ∈ verifierColumnPositions program next ctx w ∧
    let packet := (runPrefix m (OracleProgram.bind program next) w).run
    CausalStreamExposure.firstRead OracleProgramMachine.step packet = some l ∧
    (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint packet.2) ∧
    ∃ (raw : Fin 32 → Row → Fin width → F) (a b : Row → Fin 8 → Fin width → F),
      a ≠ b ∧ (∀ i row, BlockEncoder.encode points (a row) (nativeDraw k w i) = raw (nativeDraw k w i) row) ∧
      ∀ i row, BlockEncoder.encode points (b row) (nativeDraw l w i) = raw (nativeDraw l w i) row

theorem conflict_bound {A B F Row : Type} [Field F] {width : ℕ} (program : Program A) (next : A → Program B)
    (ctx : Context) (points : Fin 32 ↪ F) (bounded : ∀ w, IndexKeyBound (next (run program w).run.1) w 1) :
    law {w | TableConflict (Row := Row) (width := width) program next ctx points w} ≤
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  refine (measure_mono ?_).trans (NativeFinalColumnOverlapLifetime.observed_two_read_lifetime program
    (fun _ => inspect program next ctx) (fun _ => inspect_replay program next ctx))
  rintro w ⟨n, m, k, l, first, member, second, bytes, raw, a, b, ne, fitA, fitB⟩
  refine ⟨n, k, first, ?_⟩
  rw [inspect_at program next ctx w (bounded w) member]
  refine ⟨?_, bytes, ?_⟩
  · have pre := OracleProgramMachine.log_prefix_run n program w
    rw [OracleProgramMachine.take_run] at pre
    have handoff := log_handoff program next w m (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
    intro c hc
    obtain ⟨e, he, part⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr ((pre.trans handoff).sublist.subset (List.mem_toFinset.mp he)), part⟩
  · simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, second, Option.elim_some]
    by_contra! enough
    exact ne (FinalSourceNoNearbyPair.common_coefficients points raw a b _ _ fitA fitB enough)

theorem input_conflict_bound {A F Row Memory : Type} [Field F] {width : ℕ}
    (program : Program A) (ctx : A → NativeGoldKeySwitchInput.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : A → Memory) (opening : Context) (points : Fin 32 ↪ F)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : ∀ a, NativeTranscriptFraming.Framed (ctx a).parent) (size : ∀ a, (ctx a).table.values.length ≤ 2048)
    (small : ∀ a, ((ctx a).input.parameters 3).width.val ≤ 4 ∧ ((ctx a).input.parameters 3).numVariables.val ≤ 21) :
    law {w | TableConflict (Row := Row) (width := width) program
      (fun a => NativeGoldKeySwitchInput.program (ctx a) single (memory a)) opening points w} ≤
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law :=
  conflict_bound program _ opening points (fun w =>
    NativeFinalColumnWork.key_switch_input_program_index_bound _ single _ w quiet (framed _) (size _) (small _))

theorem extraction_conflict_bound {A F Row Memory : Type} [Field F] {width : ℕ}
    (program : Program A) (ctx : A → NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : A → Memory) (opening : Context) (points : Fin 32 ↪ F)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : ∀ a, NativeTranscriptFraming.Framed (ctx a).parent)
    (small : ∀ a, ((ctx a).input.parameters 0).width.val ≤ 4 ∧ ((ctx a).input.parameters 0).numVariables.val ≤ 21) :
    law {w | TableConflict (Row := Row) (width := width) program
      (fun a => NativeGoldKeySwitchExtraction.program (ctx a) single (memory a)) opening points w} ≤
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law :=
  conflict_bound program _ opening points (fun w =>
    NativeFinalColumnWork.key_switch_extraction_program_index_bound _ single _ w quiet (framed _) (small _))

/-- For the key-switch extraction stage, the single index-key bound
supplies the inspection allowance. Charge only the preceding interpreter run. -/
theorem extraction_expected_work {F Row Memory : Type} [Field F] {width : ℕ}
    (coins : Measure PrivateCoinReplay.Tape) (code : List PrivateCoinByteMachine.Instruction)
    (publicData : InputIndexedOracle.Input) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input)
    (ctx : PrivateCoinByteMachine.State → NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : PrivateCoinByteMachine.State → Memory)
    (opening : Context) (points : Fin 32 ↪ F)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : ∀ a, NativeTranscriptFraming.Framed (ctx a).parent)
    (small : ∀ a, ((ctx a).input.parameters 0).width.val ≤ 4 ∧ ((ctx a).input.parameters 0).numVariables.val ≤ 21)
    (bad : Set (PrivateCoinReplay.Tape × World)) (measurable : MeasurableSet bad)
    (covered : ∀ tape, ∃ fuel, ∀ w, (tape, w) ∈ bad → TableConflict (Row := Row) (width := width)
      (PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData))
      (fun a => NativeGoldKeySwitchExtraction.program (ctx a) single (memory a)) opening points w) :
    (2 : ENNReal)^135 * (coins.prod law) bad ≤ PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  rw [Measure.prod_apply measurable, ← lintegral_const_mul' ((2 : ENNReal)^135) _ (by simp),
    PrivateCoinByteWork.expectedWork_prod]
  apply lintegral_mono
  intro tape
  obtain ⟨fuel, inside⟩ := covered tape
  let program := PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData)
  apply (mul_le_mul' le_rfl ((measure_mono (fun w hit => inside w hit)).trans
    (extraction_conflict_bound program ctx single memory opening points quiet framed small))).trans
  rw [← lintegral_const_mul' ((2 : ENNReal)^135) _ (by simp)]
  apply lintegral_mono
  intro w
  change (2 : ENNReal)^135 * (((run program w).run.2.length : ENNReal) * (1/2^135)) ≤ _
  rw [mul_left_comm, one_div, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  apply (Nat.cast_le.mpr (PrivateCoinByteLogWork.log_le_work code publicData tape fuel _ w)).trans
  exact le_iSup (fun n => PrivateCoinByteWork.prefixWork code publicData privateData n (tape, w)) fuel

open NativeRootMessage (Digest)
open NativeGoldColumnAuthentication (encoding)
open NativeLookupRequestWire (Row)
open NativeTranscript (Observation)
open OracleSpec OracleComp

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

private theorem verified_payload {w : World} {history : List Observation}
    (truthful : ObservationReplay.Agrees w history)
    (clean : ¬CacheHasCollision (JointHashCache.project history).cache)
    (root dummy : Digest) (fallback : Row) (i : Fin 32) (values : Row) (leaf : Digest)
    (siblings : List.Vector Digest 5)
    (replay : simulateQ (JointHashCache.project history).cache.toPartialImpl
      (NativeMerkleVerifier.verifyPayload encoding 5 i.val values leaf root siblings) = some true) :
    MerkleAvailability.word encoding dummy fallback 5 (JointHashCache.project history).log root i = values := by
  have auth := CachedVerifierReplay.payload_of_partial_acceptance encoding dummy 5 i.val values leaf root siblings _ replay
  have recovered := CheckpointAvailability.current_payload_eq encoding dummy (JointHashCache.project history)
    (JointHashCache.project_valid w history truthful).1 clean root leaf _ _ values auth.2 auth.1
  exact congrArg (fun opt => opt.getD fallback) recovered

/-- These are the Merkle checks replayed by accepted native workers from their
shared hash cache, including when different paths were evaluated concurrently. -/
def AuthenticatedFit {F R : Type} [Field F] {width : ℕ} (points : Fin 32 ↪ F)
    (payload : Row → R → Fin width → F) (history : List Observation)
    (root : Digest) (draw : Fin 128 → Fin 32) (table : R → Fin 8 → Fin width → F) : Prop :=
  ∀ i, ∃ values leaf siblings,
    simulateQ (JointHashCache.project history).cache.toPartialImpl
      (NativeMerkleVerifier.verifyPayload encoding 5 (draw i).val values leaf root siblings) = some true ∧
    ∀ row, BlockEncoder.encode points (table row) (draw i) = payload values row

theorem authenticated_fit_of_single {F R Memory : Type} [Field F] {width : ℕ}
    (points : Fin 32 ↪ F) (payload : Row → R → Fin width → F) (ctx : Context)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory) (w : World)
    (work : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (NativeGoldPcsProgram.program ctx choose fuel memory) w).run.1 = .completed work completion)
    (parent : NativeTranscript.Transcript) (accepted : completion.status = .accepted parent)
    (history : List Observation) (truthful : ObservationReplay.Agrees w history)
    (logged : (run (NativeGoldPcsProgram.program ctx choose fuel memory) w).run.2.Sublist history)
    (height : work.geometry.height = 5) (draw : Fin 128 → Fin 32) (table : R → Fin 8 → Fin width → F)
    (fit : ∀ i, ∃ job ∈ work.jobs, job.index = (draw i).val ∧
      ∀ row, BlockEncoder.encode points (table row) (draw i) = payload job.column.values row) :
    AuthenticatedFit points payload history work.root draw table := by
  intro i
  obtain ⟨job, mem, index, fits⟩ := fit i
  obtain ⟨leaf, siblings, _, _, checked, _⟩ := NativeGoldPcsProgram.accepted_workers ctx choose fuel memory w
    work completion executed parent accepted history truthful logged job mem
  revert checked
  generalize work.geometry.height = h at height siblings ⊢
  subst h
  intro checked
  exact ⟨job.column.values, leaf, siblings, index ▸ checked, fits⟩

theorem authenticated_fit_of_batch {F R Memory : Type} [Field F] {width : ℕ}
    (points : Fin 32 ↪ F) (payload : Row → R → Fin width → F) (ctx : NativeGoldBatchPcsProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory) (w : World)
    (work : NativeGoldBatchPcsProgram.Prepared) (completion : NativeGoldBatchPcsProgram.Completion Memory work.jobs.length)
    (executed : (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) w).run.1 = .completed work completion)
    (parent : NativeTranscript.Transcript) (accepted : completion.status = .accepted parent)
    (history : List Observation) (truthful : ObservationReplay.Agrees w history)
    (logged : (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) w).run.2.Sublist history)
    (height : work.geometry.height = 5) (draw : Fin 128 → Fin 32) (table : R → Fin 8 → Fin width → F)
    (fit : ∀ i, ∃ job ∈ work.jobs, job.index = (draw i).val ∧
      ∀ row, BlockEncoder.encode points (table row) (draw i) = payload job.column.values row) :
    AuthenticatedFit points payload history work.root draw table := by
  intro i
  obtain ⟨job, mem, index, fits⟩ := fit i
  obtain ⟨leaf, siblings, _, _, checked, _⟩ := NativeGoldBatchPcsProgram.accepted_workers ctx choose fuel memory w
    work completion executed parent accepted history truthful logged job mem
  revert checked
  generalize work.geometry.height = h at height siblings ⊢
  subst h
  intro checked
  exact ⟨job.column.values, leaf, siblings, index ▸ checked, fits⟩

/-- The two openings may carry different received columns and paths. Their
common word is reconstructed from the hash observations in the combined run. -/
def AuthenticatedConflict {A B F R : Type} [Field F] {width : ℕ}
    (program : Program A) (next : A → Program B) (ctx : Context) (points : Fin 32 ↪ F)
    (payload : Row → R → Fin width → F) (w : World) : Prop :=
  let combined := OracleProgram.bind program next
  let history := (run combined w).run.2
  ∃ n m k l root, CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
    m ∈ verifierColumnPositions program next ctx w ∧
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix m combined w).run = some l ∧
    (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (runPrefix m combined w).run.2) ∧
    ∃ a b, a ≠ b ∧ AuthenticatedFit points payload history root (nativeDraw k w) a ∧
      AuthenticatedFit points payload history root (nativeDraw l w) b

theorem table_conflict_of_authenticated {A B F R : Type} [Field F] {width : ℕ}
    {program : Program A} {next : A → Program B} {ctx : Context} {points : Fin 32 ↪ F}
    {payload : Row → R → Fin width → F} {w : World}
    (authenticated : AuthenticatedConflict program next ctx points payload w)
    (collision : ¬CacheHasCollision (JointHashCache.project (run (OracleProgram.bind program next) w).run.2).cache) :
    TableConflict (Row := R) (width := width) program next ctx points w := by
  let combined := OracleProgram.bind program next
  obtain ⟨n, m, k, l, root, first, member, second, bytes, a, b, different, left, right⟩ := authenticated
  let history := (run combined w).run.2
  let dummy : Digest := fun _ => 0
  let fallback : Row := ⟨[], by decide⟩
  let word := MerkleAvailability.word encoding dummy fallback 5 (JointHashCache.project history).log root
  have fit (draw : Fin 128 → Fin 32) (table : R → Fin 8 → Fin width → F)
      (verified : AuthenticatedFit points payload history root draw table) :
      ∀ i row, BlockEncoder.encode points (table row) (draw i) = payload (word (draw i)) row := by
    intro i row
    obtain ⟨values, leaf, siblings, accept, eqn⟩ := verified i
    have recovered := verified_payload ((OracleProgram.run_replay combined).truthful w) collision
      root dummy fallback (draw i) values leaf siblings accept
    exact (eqn row).trans (congrArg (fun value => payload value row) recovered.symm)
  exact ⟨n, m, k, l, first, member, second, bytes, fun pos => payload (word pos), a, b,
    different, fit _ _ left, fit _ _ right⟩

theorem authenticated_conflict_bound {A B F R : Type} [Field F] {width : ℕ}
    (program : Program A) (next : A → Program B) (ctx : Context) (points : Fin 32 ↪ F)
    (payload : Row → R → Fin width → F)
    (bounded : ∀ w, IndexKeyBound (next (run program w).run.1) w 1) :
    law {w | AuthenticatedConflict program next ctx points payload w} ≤
      (∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law) +
      ∫⁻ w, JointHashPrefix.totalCharge (OracleProgram.bind program next) w ∂law := by
  let combined := OracleProgram.bind program next
  let collisions := {w | CacheHasCollision (JointHashCache.project (run combined w).run.2).cache}
  refine (measure_mono (t := {w | TableConflict (Row := R) (width := width) program next ctx points w} ∪ collisions) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (conflict_bound program next ctx points bounded)
      (JointHashPrefix.terminal_collision_bound combined)))
  intro w hit
  by_cases collision : w ∈ collisions
  · exact Or.inr collision
  · exact Or.inl (table_conflict_of_authenticated hit collision)

theorem authenticated_extraction_bound {A F R Memory : Type} [Field F] {width : ℕ}
    (program : Program A) (ctx : A → NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : A → Memory) (opening : Context) (points : Fin 32 ↪ F)
    (payload : Row → R → Fin width → F)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : ∀ a, NativeTranscriptFraming.Framed (ctx a).parent)
    (small : ∀ a, ((ctx a).input.parameters 0).width.val ≤ 4 ∧ ((ctx a).input.parameters 0).numVariables.val ≤ 21) :
    let next := fun a => NativeGoldKeySwitchExtraction.program (ctx a) single (memory a)
    law {w | AuthenticatedConflict program next opening points payload w} ≤
      (∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law) +
      ∫⁻ w, JointHashPrefix.totalCharge (OracleProgram.bind program next) w ∂law := by
  intro next
  exact authenticated_conflict_bound program next opening points payload (fun w =>
    NativeFinalColumnWork.key_switch_extraction_program_index_bound _ single _ w quiet (framed _) (small _))

/-- Native response checks determine each padded lane message on the shared columns. -/
theorem checked_messages_equal {F P L : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype L]
    {m block packing lanes size q r : ℕ} (domain : P ↪ F)
    (word : P → (L × Fin packing) → Fin block → F) (weights : Fin lanes → (L × Fin packing) → F)
    {a b : Fin lanes → Fin size → F} {first : Fin q → P} {second : Fin r → P}
    (left : RectangularMatrixOpeningKernel.Checks (m := m) domain word weights a first)
    (right : RectangularMatrixOpeningKernel.Checks (m := m) domain word weights b second)
    (enough : m ≤ (Finset.univ.image first ∩ Finset.univ.image second).card)
    (capacity : size ≤ m*block) : a = b := by
  obtain ⟨shared, subset, count⟩ := Finset.exists_subset_card_eq enough
  funext lane
  apply RowLayout.padded_injective capacity
  obtain ⟨_, _, unique⟩ := BlockEncoder.existsUnique_encode_on_columns domain shared
    (StructuredOpening.combine (weights lane) word) count
  apply (unique _ ?_).trans (unique _ ?_).symm
  · intro pos mem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (subset mem)).1
    exact (left lane i).symm
  · intro pos mem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (subset mem)).2
    exact (right lane i).symm

/-- Vary the transcript and proof response while keeping the commitment and evaluation query fixed. -/
def responseContext (ctx : Context) (parent : NativeTranscript.Transcript)
    (claim : Row) (opening : NativeGoldPcsOpening.Opening) : Context :=
  {ctx with transcript := parent, claimed := claim, opening := opening}

theorem same_query_claim_of_overlap (ctx : Context) (parent : NativeTranscript.Transcript)
    (claim : Row) (opening : NativeGoldPcsOpening.Opening) (w : World) (history : List Observation)
    (dummy : Digest) (a b : NativeGoldPcsWorkers.Prepared) (origin : CacheBackedSingleOpening.Origin ctx)
    (otherOrigin : CacheBackedSingleOpening.Origin (responseContext ctx parent claim opening))
    (left : SingleOpeningRectangularAcceptance.View dummy ctx w a history origin)
    (right : SingleOpeningRectangularAcceptance.View dummy (responseContext ctx parent claim opening) w b history otherOrigin)
    (enough : ctx.parameters.code.messageBlocks.val ≤ (Finset.univ.image left.draw ∩ Finset.univ.image right.draw).card) :
    SingleOpeningRectangularData.claimed ctx = SingleOpeningRectangularData.claimed (responseContext ctx parent claim opening) := by
  let other := responseContext ctx parent claim opening
  have leftRoot := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query
    ctx.claimed ctx.opening ctx.fieldFuel w a left.prepared).2.2
  have rightRoot := (NativeGoldPcsOpeningChecks.prepared_parameters other.tables other.parameters other.transcript other.root other.query
    other.claimed other.opening other.fieldFuel w b right.prepared).2.2
  have digest : left.context = right.context := Option.some.inj (left.hashed.symm.trans right.hashed)
  have logA := SourceHistoryOwnerLog.of_snapshot dummy history left.context a.root 0 left.log (left.snapshots 0)
  have logB := SourceHistoryOwnerLog.of_snapshot dummy history right.context b.root 0 right.log (right.snapshots 0)
  rw [leftRoot, digest] at logA
  rw [rightRoot] at logB
  have logs : left.log = right.log := logA.symm.trans logB
  have ca := left.structuredChecks
  have cb := right.structuredChecks
  rw [SingleOpeningSelectedWord.prepared_word dummy left.context ctx w a left.prepared origin left.log, digest, logs] at ca
  rw [SingleOpeningSelectedWord.prepared_word dummy right.context other w b right.prepared otherOrigin right.log] at cb
  have eqn := checked_messages_equal _ _ _ ca cb enough origin.capacity
  rw [left.finishes, right.finishes, eqn]
  rfl

theorem accepted_claim_conflict {A M N : Type} (program : Program A) (w : World) (dummy : Digest)
    (ctx : Context) (parent : NativeTranscript.Transcript) (claim : Row) (opening : NativeGoldPcsOpening.Opening)
    (k l : InputIndexedOracle.Input)
    (first : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx k)
    (second : NativeFinalPairedAvailability.AcceptedReceipt (Memory := N) program w (responseContext ctx parent claim opening) l)
    (blocks : ctx.parameters.code.messageBlocks.val = 8)
    (different : ctx.claimed.val.map NativeFieldRepresentation.goldValue ≠ claim.val.map NativeFieldRepresentation.goldValue) :
    NativeRootFamilyLifetime.Bad dummy (run program w).run.2 ∨
      (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image (nativeDraw l w)).card < 8 := by
  have truthful := (OracleProgram.run_replay program).truthful w
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy _ w first.work first.origin _
      first.choose first.fuel first.memory first.accepted truthful with available | bad
  · obtain ⟨a⟩ := available
    rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy _ w second.work second.origin _
        second.choose second.fuel second.memory second.accepted truthful with available | bad
    · obtain ⟨b⟩ := available
      right
      by_contra! enough
      have bits := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2^NativeGoldBlockCode.logSize ctx.parameters.code = 2^5 from first.size)
      have overlap := NativeFinalPublicReconstruction.view_overlap first second a b rfl bits bits
      have consistent := same_query_claim_of_overlap ctx parent claim opening w _ dummy _ _ _ _ a b
        (by rw [blocks]; exact enough.trans_eq overlap.symm)
      have words := congrArg List.ofFn consistent
      exact different ((NativeGoldSingleSourceMeaning.claimed_words ctx w _ a.prepared).symm.trans
        (words.trans (NativeGoldSingleSourceMeaning.claimed_words _ w _ b.prepared)))
    · exact Or.inl bad
  · exact Or.inl bad

/-- Two accepted claims at the same query and root, with a fresh attacker request
followed by an eligible verifier inspection. Both receipts are from the actual combined run. -/
def ConflictingClaims (M N : Type) {A B : Type} (program : Program A) (next : A → Program B)
    (inspection : Context) (w : World) : Prop :=
  let combined := OracleProgram.bind program next
  ∃ n m k l ctx parent claim opening,
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
    m ∈ verifierColumnPositions program next inspection w ∧
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix m combined w).run = some l ∧
    (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (runPrefix m combined w).run.2) ∧
    Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) combined w ctx k) ∧
    Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := N) combined w (responseContext ctx parent claim opening) l) ∧
    ctx.parameters.code.messageBlocks.val = 8 ∧ ctx.claimed.val.map NativeFieldRepresentation.goldValue ≠
      claim.val.map NativeFieldRepresentation.goldValue

theorem conflicting_claims_bound (M N : Type) {A B : Type} (program : Program A) (next : A → Program B)
    (inspection : Context) (dummy : Digest)
    (bounded : ∀ w, IndexKeyBound (next (run program w).run.1) w 1) :
    law {w | ConflictingClaims M N program next inspection w} ≤
      law {w | NativeRootFamilyLifetime.Bad dummy (run (OracleProgram.bind program next) w).run.2} +
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  let combined := OracleProgram.bind program next
  have overlap := NativeFinalColumnOverlapLifetime.observed_two_read_lifetime program
    (fun _ => inspect program next inspection) (fun _ => inspect_replay program next inspection)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl overlap))
  rintro w ⟨n, m, k, l, ctx, parent, claim, opening, first, member, second, bytes, ⟨a⟩, ⟨b⟩, blocks, different⟩
  rcases accepted_claim_conflict combined w dummy ctx parent claim opening k l a b blocks different with bad | few
  · exact Or.inl bad
  right
  refine ⟨n, k, first, ?_⟩
  rw [inspect_at program next inspection w (bounded w) member]
  refine ⟨?_, bytes, ?_⟩
  · have pre := OracleProgramMachine.log_prefix_run n program w
    rw [OracleProgramMachine.take_run] at pre
    have handoff := log_handoff program next w m (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
    intro c hc
    obtain ⟨e, he, part⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr ((pre.trans handoff).sublist.subset (List.mem_toFinset.mp he)), part⟩
  · simpa only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, second, Option.elim_some] using few

/-- Native extraction has at most one eligible index key. Two contradictory
accepted openings spend one checkpoint charge for the whole execution. -/
theorem extraction_conflicting_claims_bound (M N : Type) {A Memory : Type}
    (program : Program A) (ctx : A → NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : A → Memory) (inspection : Context) (dummy : Digest)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : ∀ a, NativeTranscriptFraming.Framed (ctx a).parent)
    (small : ∀ a, ((ctx a).input.parameters 0).width.val ≤ 4 ∧ ((ctx a).input.parameters 0).numVariables.val ≤ 21) :
    let next := fun a => NativeGoldKeySwitchExtraction.program (ctx a) single (memory a)
    let combined := OracleProgram.bind program next
    law {w | ConflictingClaims M N program next inspection w} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty combined).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  intro next combined
  exact (conflicting_claims_bound M N program next inspection dummy (fun w =>
    NativeFinalColumnWork.key_switch_extraction_program_index_bound _ single _ w quiet (framed _) (small _))).trans
      (add_le_add (NativeRootFamilyAudit.bad_le_charge dummy combined) le_rfl)

/-- A reference table extends all but a bounded number of columns present at the recorded root.
The table may be chosen after the run and the checkpoint may be partial. -/
def ReferenceMismatch {A Memory : Type} (program : Program A) (w : World) (dummy : Digest)
    (ctx : Context) (key : InputIndexedOracle.Input)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory) program w ctx key) (radius : ℕ) : Prop :=
  ∃ (context : Digest) (coeff : NativeFinalNoNearbyColumns.Coefficients ctx),
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.parameters) w).run.1 = some context ∧
    let log := SourceHistoryOwnerLog.selected (run program w).run.2 context ctx.root
    let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
    let known := NativeGoldSingleCandidateSeparation.knownAt dummy context ctx.root ctx.parameters.code log
    let raw := GoldCommonSourceTable.word ctx.parameters dummy context ctx.root log
    (ResponseCoefficients.sourceDiscrepancies domain known raw coeff).card ≤ radius ∧
    ctx.claimed.val.map NativeFieldRepresentation.goldValue ≠ List.ofFn
      (matrixEvaluation (SingleOpeningFixedResponseData.left ctx.parameters ctx.query)
        (SingleOpeningFixedResponseData.right ctx.parameters ctx.query)
        (RectangularMatrixResponse.extractTable domain receipt.origin.capacity
          (fun pos row => BlockEncoder.encode domain (coeff row) pos)))

theorem reference_mismatch_sparse {A Memory : Type} (program : Program A) (w : World) (dummy : Digest)
    (ctx : Context) (key : InputIndexedOracle.Input)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory) program w ctx key)
    (blocks : ctx.parameters.code.messageBlocks.val = 8) (radius : ℕ) (mismatch : ReferenceMismatch program w dummy ctx key receipt radius) :
    NativeRootFamilyLifetime.Bad dummy (run program w).run.2 ∨
      (Finset.univ.image (nativeDraw key w)).card ≤ 7 + radius := by
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (run program w).run.2
  · exact Or.inl bad
  right
  by_contra! many
  have truthful := (OracleProgram.run_replay program).truthful w
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy ctx w receipt.work receipt.origin _
    receipt.choose receipt.fuel receipt.memory receipt.accepted truthful with available | failed
  · obtain ⟨view⟩ := available
    obtain ⟨context, coeff, hashed, small, different⟩ := mismatch
    have same := Option.some.inj (hashed.symm.trans view.hashed)
    subst context
    have root := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root
      ctx.query ctx.claimed ctx.opening ctx.fieldFuel w receipt.work view.prepared).2.2
    have log := SourceHistoryOwnerLog.of_snapshot dummy _ view.context receipt.work.root 0 view.log (view.snapshots 0)
    rw [root] at log
    rw [log] at small
    have known := NativeGoldSingleCandidateSeparation.accepted_draws_known dummy ctx w receipt.work _ receipt.origin view
      receipt.choose receipt.fuel receipt.memory receipt.accepted truthful
      (fun failure => by
        apply bad
        apply NativeRootFamilyAudit.disagreement_implies_bad dummy w _ truthful
        rw [show (fun a b : Digest => Fintype.decidablePiFintype a b) =
          NativeGoldColumnAuthentication.digestDecidableEq from Subsingleton.elim _ _]
        exact failure)
    have bits := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2^NativeGoldBlockCode.logSize ctx.parameters.code = 2^5 from receipt.size)
    have card := NativeFinalPublicReconstruction.view_support receipt view bits
    let columns := NativeGoldSingleCandidateSeparation.knownAt dummy view.context ctx.root ctx.parameters.code view.log
    let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
    let raw := GoldCommonSourceTable.word ctx.parameters dummy view.context ctx.root view.log
    let omitted := ResponseCoefficients.sourceDiscrepancies domain columns raw coeff
    change omitted.card ≤ radius at small
    have subset : Finset.univ.image view.draw ⊆ columns := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact known j
    let drawn := Finset.univ.image view.draw
    have partition : (columns \ omitted) ∩ drawn = drawn \ omitted := by
      ext pos
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset h.1, h.2⟩, h.1⟩⟩
    have covered : ctx.parameters.code.messageBlocks.val ≤ ((columns \ omitted) ∩ drawn).card := by
      rw [partition, blocks]
      have total := Finset.card_sdiff_add_card_inter drawn omitted
      have count := Finset.card_le_card (Finset.inter_subset_right (s₁ := drawn) (s₂ := omitted))
      change drawn.card = _ at card
      omega
    have eqn := NativeGoldSingleCandidateSeparation.claim_eq_of_fitting_draws view (columns \ omitted)
      coeff (by
        rw [SingleOpeningSelectedWord.prepared_word dummy view.context ctx w receipt.work view.prepared receipt.origin view.log]
        intro pos mem row
        obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp mem
        by_contra diff
        apply outside
        simpa only [omitted, ResponseCoefficients.sourceDiscrepancies, Finset.mem_filter] using
          (show pos ∈ columns ∧ ∃ r, BlockEncoder.encode domain (coeff r) pos ≠ raw pos r from ⟨inside, row, diff⟩)) covered
    rw [← SingleOpeningFixedResponseData.left_native, ← SingleOpeningFixedResponseData.right_native] at eqn
    exact different ((NativeGoldSingleSourceMeaning.claimed_words ctx w _ view.prepared).symm.trans (congrArg List.ofFn eqn))
  · exact bad failed

/-- One charge for the complete checkpoint history and one sparse-draw
charge per observation cover all mismatching reference tables and receipts. -/
theorem reference_mismatch_bound (Memory : Type) {A : Type} (program : Program A) (dummy : Digest)
    (radius : ℕ) (rate : ENNReal)
    (sparse : Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(Finset.univ.image draw).card ≤ 7 + radius] ≤ rate) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory) program w ctx key),
      ctx.parameters.code.messageBlocks.val = 8 ∧ ReferenceMismatch program w dummy ctx key receipt radius} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * rate ∂law := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (NativeRootFamilyAudit.bad_le_charge dummy program)
      (NativeFinalColumnOverlapLifetime.first_read_test_lifetime program _ rate sparse)))
  rintro w ⟨ctx, key, receipt, blocks, wrong⟩
  rcases reference_mismatch_sparse program w dummy ctx key receipt blocks radius wrong with bad | few
  · exact Or.inl bad
  have seen := (SingleOpeningChallengeHistory.accepted_exposures receipt.receipt _ receipt.choose receipt.fuel
    receipt.memory receipt.accepted).1
  rw [receipt.keyEq] at seen
  obtain ⟨n, _, first, _⟩ := ProgramStreamReadCoverage.coverage program w key seen
  right
  refine ⟨n, ?_⟩
  simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
    first, Option.elim_some] using few

private theorem fourteen_columns [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(Finset.univ.image draw).card ≤ 14] ≤ (1 : ENNReal)/2^123 := by
  have cover := BalancedTwoOpeningColumns.final_known_coverage_of_minimum Finset.univ 32 14 (by simp) (by decide)
  have bound : (Nat.choose 32 14 : NNReal) * BalancedTwoOpeningColumns.miss 32 128 18 ≤ 1/2^123 := by
    rw [← NNReal.coe_le_coe]
    norm_num [BalancedTwoOpeningColumns.miss, show Nat.choose 32 14 = 471435600 by decide]
  have rate := ENNReal.coe_le_coe.mpr bound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, BalancedTwoOpeningColumns.coe_miss 32 128 18 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal)^123 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Finset.univ_inter] using cover.trans (by simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

private theorem large_key_sparse_bound {A : Type} (program : Program A) :
    law {w | ∃ n, NativeFinalColumnOverlapLifetime.firstReadPacketTest
      (fun _ key draw => 256 ≤ key.length ∧ (Finset.univ.image draw).card ≤ 14) (runPrefix n program w).run w} ≤
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^131) ∂law := by
  let rate := (1 : ENNReal)/2^131
  apply (NativeFinalColumnOverlapLifetime.first_read_packet_test_score program _ (fun _ key => (key.length : ENNReal) * rate) ?_).trans
  · apply lintegral_mono
    intro w
    refine le_trans ?_ (mul_le_mul' (ScalarLogWork.program_bytes program w) (le_rfl : rate ≤ rate))
    rw [ScalarEquationWork.totalBytes, ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro n
    unfold ScalarEquationWork.selectedBytes
    cases CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run <;> simp
  · intro packet key
    by_cases long : 256 ≤ key.length
    · simp only [long, true_and]
      apply fourteen_columns.trans
      have equal : (1 : ENNReal)/2^123 = 256 * rate := by
        have numeric : (1 : NNReal)/2^123 = 256 * (1/2^131) := by
          rw [← NNReal.coe_inj]
          norm_num
        simpa only [rate, ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^123 ≠ 0),
          ENNReal.coe_div (by positivity : (2 : NNReal)^131 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow,
          ENNReal.coe_ofNat] using congrArg (fun x : NNReal => (x : ENNReal)) numeric
      rw [equal]
      exact mul_le_mul' (by exact_mod_cast long) le_rfl
    · simp only [long, false_and, prEvent_false, zero_le]

/-- A single wrong claim against any reference within seven recovered columns
forces a checkpoint failure or a sparse 128-draw request. Each eligible
literal request contributes at least 256 bytes to the observed input work. -/
theorem seven_error_reference_bound (Memory : Type) {A : Type} (program : Program A) (dummy : Digest) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory) program w ctx key),
      ctx.parameters.code.messageBlocks.val = 8 ∧ ReferenceMismatch program w dummy ctx key receipt 7} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^131) ∂law := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (NativeRootFamilyAudit.bad_le_charge dummy program) (large_key_sparse_bound program)))
  rintro w ⟨ctx, key, receipt, blocks, wrong⟩
  rcases reference_mismatch_sparse program w dummy ctx key receipt blocks 7 wrong with bad | few
  · exact Or.inl bad
  have seen := (SingleOpeningChallengeHistory.accepted_exposures receipt.receipt _ receipt.choose receipt.fuel
    receipt.memory receipt.accepted).1
  obtain ⟨⟨before, parent, valid, fits⟩, completion, _, executed, _, _⟩ := receipt.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin ctx receipt.choose receipt.fuel receipt.memory w
    receipt.work completion executed).prepared
  obtain ⟨context, _, parsed, _⟩ := SingleOpeningPreparedChallenge.prepared_link receipt.receipt prepared before parent valid fits receipt.responseFits
  have length := NativeFinalColumnWork.key_length _ _ parsed
  rw [receipt.keyEq] at seen length
  obtain ⟨n, _, first, _⟩ := ProgramStreamReadCoverage.coverage program w key seen
  right
  refine ⟨n, ?_⟩
  simpa only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, first, Option.elim_some] using And.intro length few

/-- The selected decoder supplies the seven-column discrepancy premise itself. -/
theorem selected_reference_bound (Memory : Type) {A : Type} (program : Program A) (dummy : Digest) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory) program w ctx key)
      (context : Digest) (coeff : NativeFinalNoNearbyColumns.Coefficients ctx),
      ctx.parameters.code.messageBlocks.val = 8 ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.parameters) w).run.1 = some context ∧
      let log := SourceHistoryOwnerLog.selected (run program w).run.2 context ctx.root
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      NativeGoldKeySwitchInputNearDecoder.coefficients ctx.parameters receipt.origin.primitive dummy context ctx.root log = some coeff ∧
      ctx.claimed.val.map NativeFieldRepresentation.goldValue ≠ List.ofFn
        (matrixEvaluation (SingleOpeningFixedResponseData.left ctx.parameters ctx.query)
          (SingleOpeningFixedResponseData.right ctx.parameters ctx.query)
          (RectangularMatrixResponse.extractTable domain receipt.origin.capacity
            (fun pos row => BlockEncoder.encode domain (coeff row) pos)))} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^131) ∂law := by
  refine (measure_mono ?_).trans (seven_error_reference_bound Memory program dummy)
  rintro w ⟨ctx, key, receipt, context, coeff, blocks, hashed, selected, wrong⟩
  refine ⟨ctx, key, receipt, blocks, context, coeff, hashed, ?_, wrong⟩
  unfold NativeGoldKeySwitchInputNearDecoder.coefficients ResponseCoefficients.nearbySource at selected
  split at selected
  next found =>
    cases selected
    exact Classical.choose_spec found
  next => contradiction

/-- Failure to decode requires more recovered columns than the interpolation
dimension plus the discrepancy allowance. -/
theorem many_columns_of_decoder_none (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (dummy context : Digest) (log : NativeRootFamilySourceSelection.Log)
    (room : ctx.parameters.code.messageBlocks.val ≤ 2^NativeGoldBlockCode.logSize ctx.parameters.code)
    (absent : NativeGoldKeySwitchInputNearDecoder.coefficients ctx.parameters primitive dummy context ctx.root log = none) :
    ctx.parameters.code.messageBlocks.val + 7 <
      (NativeGoldSingleCandidateSeparation.knownAt dummy context ctx.root ctx.parameters.code log).card := by
  classical
  let known := NativeGoldSingleCandidateSeparation.knownAt dummy context ctx.root ctx.parameters.code log
  let m := ctx.parameters.code.messageBlocks.val
  let domain := GoldCommonSourceTable.domain ctx.parameters primitive
  let raw := GoldCommonSourceTable.word ctx.parameters dummy context ctx.root log
  change m + 7 < known.card
  by_contra! small
  obtain ⟨basis, basisCard, leftOut⟩ : ∃ basis : Finset (Fin (2^NativeGoldBlockCode.logSize ctx.parameters.code)),
      basis.card = m ∧ (known \ basis).card ≤ 7 := by
    by_cases enough : m ≤ known.card
    · obtain ⟨basis, sub, count⟩ := Finset.exists_subset_card_eq enough
      exact ⟨basis, count, by rw [Finset.card_sdiff_of_subset sub, count]; omega⟩
    · obtain ⟨basis, sub, _, count⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ known)
        (Nat.le_of_not_ge enough) (by simpa [m] using room)
      exact ⟨basis, count, by simp [Finset.sdiff_eq_empty_iff_subset.mpr sub]⟩
  obtain ⟨coeff, fits, _⟩ := ResponseCoefficients.existsUnique_source_on_columns domain basis raw basisCard
  have sub : ResponseCoefficients.sourceDiscrepancies domain known raw coeff ⊆ known \ basis := by
    intro pos hp
    simp only [ResponseCoefficients.sourceDiscrepancies, Finset.mem_filter] at hp
    obtain ⟨present, row, different⟩ := hp
    exact Finset.mem_sdiff.mpr ⟨present, fun h => different (fits pos h row)⟩
  have found := (Finset.card_le_card sub).trans leftOut
  unfold NativeGoldKeySwitchInputNearDecoder.coefficients ResponseCoefficients.nearbySource at absent
  split at absent
  · contradiction
  next missing => exact missing ⟨coeff, found⟩

/-- The seven-error bound applies to the native public fold whenever a nearby
coefficient table represents the public words in the verifier's coordinates. -/
theorem public_fold_reference_bound (Memory : Type) {A : Type} (program : Program A) (dummy : Digest) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory) program w ctx key)
      (context : Digest) (coeff : NativeFinalNoNearbyColumns.Coefficients ctx)
      (words : List NativeFieldRepresentation.GoldWord)
      (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work),
      ctx.parameters.code.messageBlocks.val = 8 ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.parameters) w).run.1 = some context ∧
      let log := SourceHistoryOwnerLog.selected (run program w).run.2 context ctx.root
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let known := NativeGoldSingleCandidateSeparation.knownAt dummy context ctx.root ctx.parameters.code log
      let raw := GoldCommonSourceTable.word ctx.parameters dummy context ctx.root log
      let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
          (fun pos row => BlockEncoder.encode domain (coeff row) pos)
      (ResponseCoefficients.sourceDiscrepancies domain known raw coeff).card ≤ 7 ∧
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^131) ∂law := by
  refine (measure_mono ?_).trans (seven_error_reference_bound Memory program dummy)
  rintro w ⟨ctx, key, receipt, context, coeff, words, prepared, blocks, hashed, near, publicEq, wrong⟩
  refine ⟨ctx, key, receipt, blocks, context, coeff, hashed, near, ?_⟩
  intro agrees
  obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared ctx w receipt.work prepared
  apply wrong
  refine ⟨actual, read, ?_⟩
  let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
  have folded := QueryRectangularNativeMeaning.fold_source_arity ctx.parameters ctx.query _ actual read
    geometry.2 geometry.1 (RectangularMatrixResponse.extractTable
      (GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive) receipt.origin.capacity
      (fun pos row => BlockEncoder.encode (GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive)
        (coeff row) pos))
  rw [← publicEq, folded]
  exact agrees

/-- A certified public-input opening and a reconstruction opening can use
different queries. An incorrect public fold forces a small intersection
even when the checkpoint has no nearby table. -/
theorem public_fit_wrong_overlap {A M N : Type} {program : Program A} {w : World} {dummy : Digest}
    {left right : Context} {k l : InputIndexedOracle.Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy w left k)
    (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w left k)
    (b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := N) program w right l)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (blocks : right.parameters.code.messageBlocks.val = 8) (words : List NativeFieldRepresentation.GoldWord)
    (cert : NativeFinalPublicReconstruction.PublicInputSubsetFit program w dummy k left cut a.origin a.size a.quota words)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold right words) :
    NativeRootFamilyLifetime.Bad dummy (run program w).run.2 ∨
      (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image (nativeDraw l w)).card < 8 := by
  have truthful := (OracleProgram.run_replay program).truthful w
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy right w b.work b.origin _
      b.choose b.fuel b.memory b.accepted truthful with available | failed
  · obtain ⟨later⟩ := available
    obtain ⟨work, earlier, index, _, _, _, fits, equal⟩ := cert
    obtain ⟨_, completion, _, executed, _, _⟩ := a.accepted
    have prepared := (NativeGoldPcsProgram.completed_origin left a.choose a.fuel a.memory w a.work completion executed).prepared
    have same := earlier.prepared.symm.trans prepared
    cases NativeGoldPcsWorkers.Outcome.prepared.inj same
    have bitsL := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2^NativeGoldBlockCode.logSize left.parameters.code = 2^5 from a.size)
    have bitsR := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2^NativeGoldBlockCode.logSize right.parameters.code = 2^5 from b.size)
    right
    by_contra! many
    apply wrong
    apply NativeFinalPublicReconstruction.public_fold_of_overlap earlier later parameters root index fits _ words equal
    rw [blocks, NativeFinalPublicReconstruction.view_overlap a b earlier later parameters bitsL bitsR]
    exact many
  · exact Or.inl failed

/-- Lifetime bound for a wrong reconstruction checked against an earlier
public-input fit in the same combined execution. -/
theorem public_fit_inspection_bound (M N : Type) {A B : Type} (program : Program A) (next : A → Program B)
    (inspection : Context) (dummy : Digest)
    (bounded : ∀ w, IndexKeyBound (next (run program w).run.1) w 1) :
    law {w | let combined := OracleProgram.bind program next
      ∃ (n m : ℕ) (k l : InputIndexedOracle.Input) (left rightCtx : Context) (cut : NativeFinalPairedAvailability.AtCut combined dummy w left k)
        (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) combined w left k)
        (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := N) combined w rightCtx l)
        (words : List NativeFieldRepresentation.GoldWord),
        CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
        m ∈ verifierColumnPositions program next inspection w ∧
        CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix m combined w).run = some l ∧
        (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (runPrefix m combined w).run.2) ∧
        left.parameters = rightCtx.parameters ∧ left.root = rightCtx.root ∧ rightCtx.parameters.code.messageBlocks.val = 8 ∧
        NativeFinalPublicReconstruction.PublicInputSubsetFit combined w dummy k left cut a.origin a.size a.quota words ∧
        ¬ NativeFinalPublicReconstruction.PublicFold rightCtx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty (OracleProgram.bind program next)).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  let combined := OracleProgram.bind program next
  have overlap := NativeFinalColumnOverlapLifetime.observed_two_read_lifetime program
    (fun _ => inspect program next inspection) (fun _ => inspect_replay program next inspection)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (NativeRootFamilyAudit.bad_le_charge dummy combined) overlap))
  rintro w ⟨n, m, k, l, left, rightCtx, cut, a, b, words, first, member, second, bytes, parameters, root, blocks, cert, wrong⟩
  rcases public_fit_wrong_overlap cut a b parameters root blocks words cert wrong with bad | few
  · exact Or.inl bad
  right
  refine ⟨n, k, first, ?_⟩
  rw [inspect_at program next inspection w (bounded w) member]
  refine ⟨?_, bytes, ?_⟩
  · have pre := OracleProgramMachine.log_prefix_run n program w
    rw [OracleProgramMachine.take_run] at pre
    have handoff := log_handoff program next w m (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
    intro c hc
    obtain ⟨e, he, part⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr ((pre.trans handoff).sublist.subset (List.mem_toFinset.mp he)), part⟩
  · simpa only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, second, Option.elim_some] using few

/-- An actual verified key-switch input supplies the public table. A wrong
later fold with the same root is covered by the receipt, matrix, checkpoint,
and erasure events or by fewer than eight common sampled columns. -/
theorem key_switch_wrong_fold_cases {A Memory LeftMemory RightMemory : Type}
    (program : Program A) (world : World) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (positive : (ctx.front.input.parameters 3).width.val ≠ 0)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts)
    (dummy : Digest) (allocated : Context) (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (early late : InputIndexedOracle.Input)
    (first : NativeFinalPairedAvailability.AtCut program dummy world (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (leftReceipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := LeftMemory) program world
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (fixed : receipt.call.source.parameters = allocated.parameters)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (right : Context)
    (rightReceipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : receipt.call.source.parameters = right.parameters)
    (root : (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values) :
    ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
    NativeFinalPublicReconstruction.SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin ∨
    (Finset.univ.image (nativeDraw early world) ∩ Finset.univ.image (nativeDraw late world)).card < 8 := by
  classical
  by_cases coverage : ProgramReceiptCoverage.Bad program world
  · exact Or.inl coverage
  right
  by_cases collision : ProgramReceiptCollision.Bad program world
  · exact Or.inl collision
  right
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (run program world).run.2
  · exact Or.inl bad
  right
  by_cases enough : 8 ≤ (Finset.univ.image (nativeDraw early world)).card
  · have truthful := (OracleProgram.run_replay program).truthful world
    have safe := fun failure => bad (NativeRootFamilyAudit.disagreement_implies_bad dummy world _ truthful failure)
    rw [show (fun a b : Digest => Fintype.decidablePiFintype a b) =
      NativeGoldColumnAuthentication.digestDecidableEq from Subsingleton.elim _ _] at safe
    let left := receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before
    have cert := NativeFinalPublicReconstruction.native_known_input_subset_reference
      (P := NativeFinalPublicReconstruction.PublicInputSubsetFit program world dummy early left first
        leftReceipt.origin leftReceipt.size leftReceipt.quota reached.product.front.table.values)
      program world ctx single batch memory reached result computed observed framed accumulator output positive
      receipt member dummy allocated allocatedOrigin early first leftReceipt fixed messages enough safe coverage collision
      (fun _ _ work view index hctx hlog hdraw fits equal => ⟨work, view, index, hctx, hlog, hdraw, fits, equal⟩)
    rcases cert with fit | matrix | checkpoint | erased
    · have blocks : right.parameters.code.messageBlocks.val = 8 := by rw [← parameters, fixed, messages]
      rcases public_fit_wrong_overlap first leftReceipt rightReceipt parameters root blocks _ fit wrong with failed | few
      · exact (bad failed).elim
      · exact Or.inr (Or.inr few)
    · exact Or.inl matrix
    · exact (bad checkpoint).elim
    · exact Or.inr (Or.inl erased)
  · exact Or.inr (Or.inr (lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_left)) (Nat.lt_of_not_ge enough)))

/-- The combined exceptional probability for native key-switch reconstruction
with eight shared columns charges the receipt hazards once per execution. -/
theorem key_switch_shared_columns_bound (Memory L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (domain : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
      (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
      (result : NativeGoldKeySwitchExtraction.Outcome Memory) (receipt : NativeGoldRelationOpenings.Receipt Memory)
      (early late : InputIndexedOracle.Input) (later : Context),
      let left := receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧
      Nonempty (NativeFinalPairedAvailability.AtCut program dummy w left early) ∧
      Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w left early) ∧
      Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w later late) ∧
      receipt.call.source.parameters = allocated.parameters ∧ receipt.call.source.parameters = later.parameters ∧
      left.root = later.root ∧ 8 ≤ (Finset.univ.image (nativeDraw early w) ∩ Finset.univ.image (nativeDraw late w)).card ∧
      ¬ NativeFinalPublicReconstruction.PublicFold later reached.product.front.table.values} ≤
      (((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) := by
  have erasure := NativeFinalPublicReconstruction.subset_erasure_or_receipt_lifetime
    (Memory := Memory) program dummy allocated origin domain messages width
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated origin.primitive domain messages width
  have checkpoint := NativeRootFamilyAudit.bad_le_charge dummy program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add erasure ((measure_union_le _ _).trans (add_le_add checkpoint matrix))))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, early, late, later, computed, observed, framed,
    acc, out, pos, member, ⟨first⟩, ⟨a⟩, ⟨b⟩, fixed, parameters, root, overlap, wrong⟩
  rcases key_switch_wrong_fold_cases program w ctx single batch memory reached result computed observed framed acc out pos
      receipt member dummy allocated origin early late first a fixed messages later b parameters root wrong with
    coverage | collision | bad | failed | erased | few
  · exact Or.inl (Or.inr (Or.inl coverage))
  · exact Or.inl (Or.inr (Or.inr collision))
  · exact Or.inr (Or.inl bad)
  · exact Or.inr (Or.inr failed)
  · exact Or.inl (Or.inl erased)
  · exact (Nat.not_lt_of_ge overlap few).elim

/-- The execution and receipts used to test a wrong native public fold at two
literal oracle inputs, before imposing an order on their observations. -/
def WrongKeySwitchPair (Memory L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (w : World) (early late : InputIndexedOracle.Input) : Prop :=
    ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
      (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
      (result : NativeGoldKeySwitchExtraction.Outcome Memory) (receipt : NativeGoldRelationOpenings.Receipt Memory)
      (later : Context),
      let left := receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧
      Nonempty (NativeFinalPairedAvailability.AtCut program dummy w left early) ∧
      Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w left early) ∧
      Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w later late) ∧
      receipt.call.source.parameters = allocated.parameters ∧ receipt.call.source.parameters = later.parameters ∧
      left.root = later.root ∧ ¬ NativeFinalPublicReconstruction.PublicFold later reached.product.front.table.values

/-- All overlap sizes are included when the earlier input is read by the prefix
and the later input is freshly inspected after the earlier column bytes are visible. -/
theorem inspected_key_switch_bound (Memory L R : Type) {A B : Type} (program : Program A) (next : A → Program B)
    (inspection allocated : Context) (dummy : Digest) (origin : CacheBackedSingleOpening.Origin allocated)
    (domain : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (bounded : ∀ w, IndexKeyBound (next (run program w).run.1) w 1) :
    let combined := OracleProgram.bind program next
    law {w | ∃ n m k l,
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
      m ∈ verifierColumnPositions program next inspection w ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix m combined w).run = some l ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (runPrefix m combined w).run.2) ∧
      WrongKeySwitchPair Memory L R combined dummy allocated w k l} ≤
      ((((∫⁻ w, ((run combined w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge combined w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge combined w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty combined).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ∫⁻ w, ((run combined w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law)) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  intro combined
  have dense := key_switch_shared_columns_bound Memory L R combined dummy allocated origin domain messages width
  have sparse := NativeFinalColumnOverlapLifetime.observed_two_read_lifetime program
    (fun _ => inspect program next inspection) (fun _ => inspect_replay program next inspection)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add dense sparse))
  rintro w ⟨n, m, k, l, first, member, second, bytes, pair⟩
  by_cases enough : 8 ≤ (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image (nativeDraw l w)).card
  · obtain ⟨ctx, single, batch, memory, reached, result, receipt, later, computed, observed, framed, acc, out,
      pos, included, cut, a, b, fixed, parameters, root, wrong⟩ := pair
    exact Or.inl ⟨ctx, single, batch, memory, reached, result, receipt, k, l, later, computed, observed, framed,
      acc, out, pos, included, cut, a, b, fixed, parameters, root, enough, wrong⟩
  right
  change CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix m (OracleProgram.bind program next) w).run = some l at second
  have few := Nat.lt_of_not_ge enough
  refine ⟨n, k, first, ?_⟩
  rw [inspect_at program next inspection w (bounded w) member]
  refine ⟨?_, bytes, ?_⟩
  · have pre := OracleProgramMachine.log_prefix_run n program w
    rw [OracleProgramMachine.take_run] at pre
    have handoff := log_handoff program next w m (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
    intro c hc
    obtain ⟨e, he, part⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr ((pre.trans handoff).sublist.subset (List.mem_toFinset.mp he)), part⟩
  · simpa only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, second, Option.elim_some] using few

/-- Completing the earlier opening before the verifier handoff establishes
both its first read and visibility of all 128 sampled bytes at inspection. -/
theorem prefix_receipt_key_switch_bound (Memory L R : Type) {A B : Type} (program : Program A) (next : A → Program B)
    (inspection allocated : Context) (dummy : Digest) (origin : CacheBackedSingleOpening.Origin allocated)
    (domain : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (bounded : ∀ w, IndexKeyBound (next (run program w).run.1) w 1) :
    let combined := OracleProgram.bind program next
    law {w | ∃ (m : ℕ) (k l : InputIndexedOracle.Input) (earlyCtx : Context),
      Nonempty (NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w earlyCtx k) ∧
      m ∈ verifierColumnPositions program next inspection w ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix m combined w).run = some l ∧
      WrongKeySwitchPair Memory L R combined dummy allocated w k l} ≤
      ((((∫⁻ w, ((run combined w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge combined w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge combined w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty combined).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ∫⁻ w, ((run combined w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law)) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  intro combined
  refine (measure_mono ?_).trans (inspected_key_switch_bound Memory L R program next inspection allocated dummy origin
    domain messages width bounded)
  rintro w ⟨m, k, l, earlyCtx, ⟨receipt⟩, member, second, wrong⟩
  have seen := (SingleOpeningChallengeHistory.accepted_exposures receipt.receipt _ receipt.choose receipt.fuel
    receipt.memory receipt.accepted).1
  rw [receipt.keyEq] at seen
  obtain ⟨n, _, first, _⟩ := ProgramStreamReadCoverage.coverage program w k seen
  refine ⟨n, m, k, l, first, member, second, ?_, wrong⟩
  obtain ⟨_, completion, _, executed, _, observed⟩ := receipt.accepted
  have completed := NativeGoldPcsProgram.completed_origin earlyCtx receipt.choose receipt.fuel receipt.memory w
    receipt.work completion executed
  have sub : (run earlyCtx.prefix w).run.2.Sublist (run program w).run.2 := by
    apply List.Sublist.trans _ observed
    rw [completed.log]
    exact List.sublist_append_left _ _
  have packet := SingleOpeningChallengeHistory.prepared_column_read receipt.receipt
  rw [receipt.keyEq, receipt.quota] at packet
  have handoff := log_handoff program next w m (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
  intro i
  apply Finset.mem_biUnion.mpr
  refine ⟨_, List.mem_toFinset.mpr ((sub.trans handoff.sublist).subset packet), ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨8*i.val, Finset.mem_range.mpr ?_, by simp⟩
  rw [InputIndexedOracle.bytes_length]
  have bound := i.isLt
  omega

private theorem twenty_four_coverage (known : Finset (Fin 32)) (enough : 24 ≤ known.card)
    [SampleableType (Fin 128 → Fin 32)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[(known ∩ Finset.univ.image draw).card < 8] ≤
      (1 : ENNReal) / 2 ^ 121 := by
  have coverage := BalancedTwoOpeningColumns.final_known_coverage_of_minimum known 24 7 enough (by decide)
  have rationalBound : (Nat.choose 24 7 : NNReal) * BalancedTwoOpeningColumns.miss 32 128 17 ≤ (1 : NNReal) / 2 ^ 121 := by
    rw [← NNReal.coe_le_coe]
    norm_num [BalancedTwoOpeningColumns.miss, show Nat.choose 24 7 = 346104 by decide]
  have rate := ENNReal.coe_le_coe.mpr rationalBound
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, BalancedTwoOpeningColumns.coe_miss 32 128 17 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal) ^ 121 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Nat.lt_succ_iff] using coverage.trans (by
    simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

private theorem quoted_support_byte_bound {A : Type} (program : Program A)
    (known : InputIndexedOracle.Input → Finset (Fin 32)) :
    law {w | ∃ n, NativeFinalColumnOverlapLifetime.firstReadPacketTest
      (fun _ key draw => 256 ≤ key.length ∧ 24 ≤ (known key).card ∧ (known key ∩ Finset.univ.image draw).card < 8) (runPrefix n program w).run w} ≤
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law := by
  let rate := (1 : ENNReal)/2^129
  apply (NativeFinalColumnOverlapLifetime.first_read_packet_test_score program _ (fun _ key => (key.length : ENNReal) * rate) ?_).trans
  · apply lintegral_mono
    intro w
    refine le_trans ?_ (mul_le_mul' (ScalarLogWork.program_bytes program w) (le_rfl : rate ≤ rate))
    rw [ScalarEquationWork.totalBytes, ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro n
    unfold ScalarEquationWork.selectedBytes
    cases CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run <;> simp
  · intro packet key
    by_cases long : 256 ≤ key.length
    · simp only [long, true_and]
      by_cases enough : 24 ≤ (known key).card
      case neg => simp only [enough, false_and, prEvent_false, zero_le]
      simp only [enough, true_and]
      apply (twenty_four_coverage (known key) enough).trans
      have equal : (1 : ENNReal)/2^121 = 256 * rate := by
        have numeric : (1 : NNReal)/2^121 = 256 * (1/2^129) := by
          rw [← NNReal.coe_inj]
          norm_num
        simpa only [rate, ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^121 ≠ 0),
          ENNReal.coe_div (by positivity : (2 : NNReal)^129 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow,
          ENNReal.coe_ofNat] using congrArg (fun x : NNReal => (x : ENNReal)) numeric
      rw [equal]
      exact mul_le_mul' (by exact_mod_cast long) le_rfl
    · simp only [long, false_and, prEvent_false, zero_le]

/-- A later receipt may replay an oracle input first read anywhere in the run.
Charge that original read when the inputs coincide or the later input quotes
the earlier draw with at least 24 distinct columns. -/
theorem replayed_key_switch_bound (Memory L R : Type) {A : Type} (program : Program A)
    (dummy : Digest) (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (domain : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (ancestor : InputIndexedOracle.Input → Option InputIndexedOracle.Input) :
    law {w | ∃ k l, WrongKeySwitchPair Memory L R program dummy allocated w k l ∧
      (k = l ∨ ancestor l = some k ∧ NativeIndexQuoteView.draw 5 128 k l = some (nativeDraw k w) ∧
        24 ≤ (Finset.univ.image (nativeDraw k w)).card)} ≤
      ((((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law)) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law) +
        ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) := by
  have dense := key_switch_shared_columns_bound Memory L R program dummy allocated origin domain messages width
  have reused := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  let known (l : InputIndexedOracle.Input) := ((ancestor l).bind (fun k => NativeIndexQuoteView.draw 5 128 k l)).elim ∅ (fun draw => Finset.univ.image draw)
  have quoted := quoted_support_byte_bound program known
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add dense ((measure_union_le _ _).trans (add_le_add reused quoted))))
  rintro w ⟨k, l, pair, linked⟩
  obtain ⟨ctx, single, batch, memory, reached, result, receipt, later, computed, observed, framed, acc, out,
      pos, included, cut, a, ⟨b⟩, fixed, parameters, root, wrong⟩ := pair
  by_cases enough : 8 ≤ (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image (nativeDraw l w)).card
  · exact Or.inl ⟨ctx, single, batch, memory, reached, result, receipt, k, l, later, computed, observed, framed,
      acc, out, pos, included, cut, a, ⟨b⟩, fixed, parameters, root, enough, wrong⟩
  right
  have seen := (SingleOpeningChallengeHistory.accepted_exposures b.receipt _ b.choose b.fuel b.memory b.accepted).1
  rw [b.keyEq] at seen
  obtain ⟨n, _, first, _⟩ := ProgramStreamReadCoverage.coverage program w l seen
  rcases linked with rfl | ⟨selected, quote, support⟩
  · left
    refine ⟨n, ?_⟩
    simp only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
      first, Option.elim_some]
    rw [Finset.inter_self] at enough
    omega
  · right
    refine ⟨n, ?_⟩
    have parsedLength : 256 ≤ l.length := by
      obtain ⟨⟨before, parent, valid, fits⟩, completion, _, executed, _, _⟩ := b.accepted
      have prepared := (NativeGoldPcsProgram.completed_origin later b.choose b.fuel b.memory w
        b.work completion executed).prepared
      obtain ⟨_, _, parsed, _⟩ := SingleOpeningPreparedChallenge.prepared_link b.receipt prepared before parent valid fits b.responseFits
      have length := NativeFinalColumnWork.key_length _ _ parsed
      rwa [b.keyEq] at length
    simpa only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, first, Option.elim_some, known,
      selected, Option.bind_some, quote] using And.intro parsedLength (And.intro support (Nat.lt_of_not_ge enough))

open NativeFinalNoNearbyColumns (recovered fitting nativeHits)

/-- A competing table shares at most seven recovered columns with the public
table. The confinement event occurs at the original read of this exact key. -/
theorem public_fold_confinement_at_read {A M : Type} {program : Program A} {w : World} {dummy : Digest}
    {ctx : Context} {key : InputIndexedOracle.Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
    (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord)
    (radius : ℕ) (blocks : ctx.parameters.code.messageBlocks.val = 8)
    (near : let known := recovered dummy ctx cut.decoded cut.source
      known.card ≤ (fitting ctx receipt.origin.primitive known
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) reference).card + radius)
    (publicEq : let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold ctx words) :
    NativeRootFamilyLifetime.Bad dummy (run program w).run.2 ∨
    NativeFinalMatrixSeparation.Failure dummy ctx receipt.origin.primitive program w ∨
    NativeFinalNoNearbyColumns.FailureAt dummy ctx receipt.origin.primitive program w cut.read.position (7 + radius) ∨
    (Finset.univ.image (nativeDraw key w)).card ≤ 7 := by
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (run program w).run.2
  · exact Or.inl bad
  right
  have safe := fun failure => bad (NativeRootFamilyAudit.disagreement_implies_bad dummy w _
    ((OracleProgram.run_replay program).truthful w) failure)
  rw [show (fun a b : Digest => Fintype.decidablePiFintype a b) =
    NativeGoldColumnAuthentication.digestDecidableEq from Subsingleton.elim _ _] at safe
  rcases NativeFinalNoNearbyColumns.native_separation_or_failure cut receipt with matrix | failed | separated
  · exact Or.inl matrix
  · exact (bad failed).elim
  right
  let known := recovered dummy ctx cut.decoded cut.source
  let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
  let hits := nativeHits dummy ctx receipt.origin.primitive cut.decoded cut.source receipt.receipt.state
  by_cases small : hits.card ≤ 7 + radius
  · exact Or.inl (NativeFinalNoNearbyColumns.accepted_matching_event cut receipt (7 + radius) small safe)
  right
  by_contra! many
  have enough : ctx.parameters.code.messageBlocks.val ≤ hits.card := by rw [blocks]; omega
  obtain ⟨index, fit⟩ := NativeFinalNoNearbyColumns.matching_fits ctx receipt.origin.primitive known raw
    (SingleOpeningRecoveredMatrix.random ctx receipt.receipt.state) _ separated enough
  let coeff := ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive)
    known raw index
  change hits = fitting ctx receipt.origin.primitive known raw coeff at fit
  have same : coeff = reference := by
    by_contra different
    have count := (NativeFinalNoNearbyColumns.conflicting_fitting_sets ctx receipt.origin.primitive known raw
      coeff reference blocks different).2
    rw [← fit] at count
    change known.card ≤ (fitting ctx receipt.origin.primitive known raw reference).card + radius at near
    omega
  rw [same] at fit
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy ctx w receipt.work receipt.origin _
      receipt.choose receipt.fuel receipt.memory receipt.accepted ((OracleProgram.run_replay program).truthful w) with available | failed
  · obtain ⟨view⟩ := available
    have inside := NativeFinalNoNearbyColumns.view_draws_matching cut receipt view safe
    have bits := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2^NativeGoldBlockCode.logSize ctx.parameters.code = 2^5 from receipt.size)
    apply wrong
    apply NativeFinalPublicReconstruction.public_fold_of_fitting_coefficients cut receipt view reference words
      (fun j => fit ▸ inside j) _ publicEq
    rw [blocks, NativeFinalPublicReconstruction.view_support receipt view bits]
    omega
  · exact bad failed

theorem nine_errors_public_fold_cases {A M : Type} {program : Program A} {w : World} {dummy : Digest}
    {ctx : Context} {key : InputIndexedOracle.Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
    (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord)
    (blocks : ctx.parameters.code.messageBlocks.val = 8)
    (near : let known := recovered dummy ctx cut.decoded cut.source
      known.card ≤ (fitting ctx receipt.origin.primitive known
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) reference).card + 9)
    (publicEq : let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold ctx words) :
    NativeRootFamilyLifetime.Bad dummy (run program w).run.2 ∨
    NativeFinalMatrixSeparation.Failure dummy ctx receipt.origin.primitive program w ∨
    NativeFinalNoNearbyColumns.Failure dummy ctx receipt.origin.primitive program w 16 ∨
    (Finset.univ.image (nativeDraw key w)).card ≤ 7 := by
  exact (public_fold_confinement_at_read cut receipt prepared reference words 9 blocks near publicEq wrong).imp_right
    (fun h => h.imp_right (fun x => x.imp_left NativeFinalNoNearbyColumns.FailureAt.failure))

/-- Lifetime bound for any accepted public fold with at most nine recovered
column discrepancies at the allocated parameters. -/
theorem nine_errors_public_fold_bound (M : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
      (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
      (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord),
      let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let known := recovered dummy ctx cut.decoded cut.source
      let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      ctx.parameters = allocated.parameters ∧
      known.card ≤ (fitting ctx receipt.origin.primitive known raw reference).card + 9 ∧
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^128) ∂law) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)) := by
  have confined := NativeFinalNoNearbyColumns.lifetime_at program dummy allocated primitive 16 size quota
  have rate := NativeFinalNoNearbyColumns.rate_le 16 128 (by rw [← NNReal.coe_le_coe]; norm_num)
  have paid := confined.trans (lintegral_mono (fun _ => mul_le_mul' le_rfl rate))
  have thin := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated primitive size messages width
  have checkpoint := NativeRootFamilyAudit.bad_le_charge dummy program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add checkpoint
    ((measure_union_le _ _).trans (add_le_add matrix ((measure_union_le _ _).trans (add_le_add paid thin))))))
  rintro w ⟨ctx, key, cut, receipt, prepared, reference, words, fixed, near, eqn, wrong⟩
  rcases nine_errors_public_fold_cases cut receipt prepared reference words (fixed ▸ messages) near eqn wrong with
    failed | separated | small | few
  · exact Or.inl failed
  · exact Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program w dummy ctx allocated fixed
      receipt.origin.primitive primitive).mp separated))
  · exact Or.inr (Or.inr (Or.inl ((NativeFinalNoNearbyColumns.failure_congr program w dummy ctx allocated fixed
      receipt.origin.primitive primitive 16).mp small)))
  · refine Or.inr (Or.inr (Or.inr ⟨cut.read.position, ?_⟩))
    simp only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
      cut.read.selected, Option.elim_some]
    exact few

/-- Use the literal request length to pay for the full support allowed by the
public reference's discrepancy radius. -/
theorem public_fold_request_bytes_bound (M : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (radius minBytes : ℕ) (price : ENNReal)
    (calibrated : NativeFinalNoNearbyColumns.rate (7 + radius) ≤ (minBytes : ENNReal) * price) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
      (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
      (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord),
      let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let known := recovered dummy ctx cut.decoded cut.source
      let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      ctx.parameters = allocated.parameters ∧ minBytes ≤ key.length ∧
      known.card ≤ (fitting ctx receipt.origin.primitive known raw reference).card + radius ∧
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
       ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * price ∂law) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)) := by
  have paid := NativeFinalColumnWork.byte_lifetime_of_min_request_length program dummy allocated primitive (7 + radius)
    minBytes size quota price calibrated
  have thin := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated primitive size messages width
  have checkpoint := NativeRootFamilyAudit.bad_le_charge dummy program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add checkpoint
    ((measure_union_le _ _).trans (add_le_add matrix ((measure_union_le _ _).trans (add_le_add paid thin))))))
  rintro w ⟨ctx, key, cut, receipt, prepared, reference, words, fixed, long, near, eqn, wrong⟩
  rcases public_fold_confinement_at_read cut receipt prepared reference words radius (fixed ▸ messages) near eqn wrong with
    failed | separated | small | few
  · exact Or.inl failed
  · exact Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program w dummy ctx allocated fixed
      receipt.origin.primitive primitive).mp separated))
  · refine Or.inr (Or.inr (Or.inl ⟨cut.read.position, ?_, ?_⟩))
    · simpa only [ScalarEquationWork.selectedBytes, cut.read.selected] using long
    · exact (NativeFinalNoNearbyColumns.event_congr _ w dummy ctx allocated fixed
        receipt.origin.primitive primitive (7 + radius)).mp small
  · refine Or.inr (Or.inr (Or.inr ⟨cut.read.position, ?_⟩))
    simp only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
      cut.read.selected, Option.elim_some]
    exact few

/-- For ten discrepancies the exact integer threshold at a price of 2^-129
per input byte is 4690 bytes. -/
theorem ten_errors_byte_calibration :
    NativeFinalNoNearbyColumns.rate (7 + 10) ≤ (4690 : ENNReal) * (1/2^129) := by
  have exactBound : ((17 : NNReal)/32)^128 ≤ 4690 * (1/2^129) := by
    rw [← NNReal.coe_le_coe]
    norm_num
  simpa only [NativeFinalNoNearbyColumns.rate, Nat.reduceAdd, Nat.cast_ofNat, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0), ENNReal.coe_mul,
    ENNReal.coe_div (by positivity : (2 : NNReal)^129 ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one] using
      ENNReal.coe_le_coe.mpr exactBound

/-- The parent transcript and both response vectors are present in the
literal request. Even the shortest native word encoding occupies one byte. -/
theorem accepted_response_request_length {M A : Type} {program : Program A} {ctx : Context} {w : World}
    {key : InputIndexedOracle.Input}
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work) :
    (receipt.receipt.parent w).input.length +
      2 * (ctx.parameters.width.val * 2^(ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val)) ≤
      key.length := by
  have checked := NativeGoldPcsCheckedFrames.prepared_checks ctx w receipt.work prepared
  have sizes := NativeBrakedownParameters.computed_sizes NativeGoldBlockCode.description ctx.parameters _ checked.1
  have shape := (NativeGoldPcsOpening.check_iff _ _ _).mp checked.2.1
  have test := LookupRequestPayloadSize.row_length ctx.opening.test
  have evaluation := LookupRequestPayloadSize.row_length ctx.opening.evaluation
  rw [shape.test, sizes.2.2.2.2.2.2.1, sizes.1] at test
  rw [shape.evaluation, sizes.2.2.2.2.2.2.1, sizes.1] at evaluation
  apply LE.le.trans_eq _ (congrArg List.length receipt.keyEq)
  change _ ≤ (SingleOpeningColumnLaw.boundInput (receipt.receipt.parent w) NativeGoldPcsColumns.label
    ctx.parameters.code.blocks ctx.parameters.queries ctx.opening).length
  rw [SingleOpeningColumnLaw.boundInput_eq]
  simp only [List.length_append, TranscriptFrame.encode_length, SingleOpeningColumnLaw.payload,
    NativeGoldPcsWire.responses_encode]
  omega

/-- A sufficiently large geometry or accumulated transcript discharges the
ten-discrepancy byte threshold directly at the accepted receipt. -/
theorem ten_errors_response_geometry_bound (M : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
      (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
      (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord),
      let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let known := recovered dummy ctx cut.decoded cut.source
      let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      ctx.parameters = allocated.parameters ∧ 4690 ≤ (receipt.receipt.parent w).input.length +
        2 * (ctx.parameters.width.val * 2^(ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val)) ∧
      known.card ≤ (fitting ctx receipt.origin.primitive known raw reference).card + 10 ∧
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
       ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)) := by
  refine (measure_mono ?_).trans (public_fold_request_bytes_bound M program dummy allocated primitive
    size quota messages width 10 4690 _ ten_errors_byte_calibration)
  rintro w ⟨ctx, key, cut, receipt, prepared, reference, words, fixed, large, near, publicEq, wrong⟩
  exact ⟨ctx, key, cut, receipt, prepared, reference, words, fixed,
    large.trans (accepted_response_request_length receipt prepared), near, publicEq, wrong⟩

private theorem digest_vector_minimum (v : NativePrefixCodec.Vector Digest) :
    64 * v.val.length ≤ (NativeGoldPbsSetupWire.rootsCodec.encode v).length := by
  have body (ds : List Digest) : (ds.flatMap NativeByteCodec.digest.encode).length = 64 * ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have bytes : (NativeByteCodec.digest.encode d).length = 64 := by change (List.ofFn d).length = 64; simp
      simp only [List.flatMap_cons, List.length_append, bytes, ih, List.length_cons, Nat.mul_succ]
      omega
  change _ ≤ (NativeUsizeMessage.encode ⟨v.val.length, v.property⟩ ++ v.val.flatMap NativeByteCodec.digest.encode).length
  rw [List.length_append, body]
  omega

/-- For the original Goldilocks dimensions the key-switch binding alone pays
the ten-error threshold, even with shortest encodings of all public words. -/
theorem original_key_switch_binding_bytes (parent : NativeTranscript.Transcript) (input : NativeGoldKeySwitchWire.Input)
    (w : World) (bound : NativeGoldKeySwitchBinding.Bound)
    (computed : (run (NativeGoldKeySwitchBinding.binding parent input) w).run.1 = some bound)
    (ringSize : input.key.config.n.val = 1024) (lwe : input.key.config.lwe.val = 728)
    (bits : input.key.config.bits.val = 5) :
    4690 ≤ bound.parent.input.length := by
  have origin := NativeGoldKeySwitchBinding.binding_origin parent input w bound computed
  obtain ⟨cfg, _, counted, bitEq, _, _⟩ := NativeGoldKeySwitchWire.digits_spec _ _ origin.2.1
  obtain ⟨_, countEq, _, _⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ counted
  have base : NativeGoldPbsDigits.radix cfg.bits = 32 := by simp only [NativeGoldPbsDigits.radix, bitEq, bits]; decide
  have digitCount : bound.digits.val = 13 := by
    rw [countEq]
    generalize_proofs h
    revert h
    rw [base]
    intro h
    norm_num [NativeFields.goldilocksModulus, NativeGoldPbsDigits.loop]
  obtain ⟨_, ctxCount, _, coeffCount, evalCount, accCount, outCount⟩ :=
    NativeGoldKeySwitchBindingFrames.checked_counts parent input w bound computed
  have acc := LookupRequestPayloadSize.row_length input.accumulator
  have out := LookupRequestPayloadSize.row_length input.outputA
  have contexts := digest_vector_minimum bound.contexts
  change 64 * bound.contexts.val.length ≤ ((NativePrefixCodec.vector NativeByteCodec.digest).encode bound.contexts).length at contexts
  have coeff := digest_vector_minimum input.proof.coefficients
  have evals := digest_vector_minimum input.proof.evaluations
  rw [origin.2.2.2.2]
  change 4690 ≤ ((_ : List _) ++ TranscriptFrame.encode ⟨1, _, NativeGoldKeySwitchBinding.payload input bound.contexts⟩).length
  simp only [NativeGoldKeySwitchBinding.payload, List.length_append, TranscriptFrame.encode_length]
  omega

theorem original_key_switch_receipt_bytes {M A : Type} {program : Program A} {ctx : Context} {w : World}
    {key : InputIndexedOracle.Input} (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
    (parent : NativeTranscript.Transcript) (input : NativeGoldKeySwitchWire.Input) (bound : NativeGoldKeySwitchBinding.Bound)
    (computed : (run (NativeGoldKeySwitchBinding.binding parent input) w).run.1 = some bound)
    (ringSize : input.key.config.n.val = 1024) (lwe : input.key.config.lwe.val = 728) (bits : input.key.config.bits.val = 5)
    (extendsBinding : NativeTranscriptExtension.Extends bound.parent ctx.transcript)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21) :
    4690 ≤ key.length := by
  have large := original_key_switch_binding_bytes parent input w bound computed ringSize lwe bits
  have domain := NativeGoldPcsCheckedFrames.prepared_domain ctx w receipt.work prepared width arity
  have binding := NativeGoldPcsTranscriptExtension.binding ctx w receipt.receipt.bound receipt.receipt.binding domain
  have collect := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus ctx.fieldFuel receipt.receipt.bound
    .vector NativeGoldPcsPrelude.randomLabel receipt.work.geometry.randomCount w (by decide +kernel)
    receipt.receipt.state receipt.receipt.next receipt.receipt.field
  have whole := (extendsBinding.trans binding).trans collect
  obtain ⟨suffix, _, copied, _⟩ := whole
  rw [receipt.receipt.finished_parent] at copied
  have size := accepted_response_request_length receipt prepared
  rw [copied, List.length_append] at size
  omega

/-- For openings extending the original key-switch binding, the public
configuration discharges the byte calibration for ten column discrepancies. -/
theorem original_key_switch_ten_errors_bound (M : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
      (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
      (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord),
      let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let known := recovered dummy ctx cut.decoded cut.source
      let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      ctx.parameters = allocated.parameters ∧ ctx.parameters.numVariables.val ≤ 21 ∧
      (∃ (parent : NativeTranscript.Transcript) (input : NativeGoldKeySwitchWire.Input) (bound : NativeGoldKeySwitchBinding.Bound),
        (run (NativeGoldKeySwitchBinding.binding parent input) w).run.1 = some bound ∧
        input.key.config.n.val = 1024 ∧ input.key.config.lwe.val = 728 ∧ input.key.config.bits.val = 5 ∧
        NativeTranscriptExtension.Extends bound.parent ctx.transcript) ∧
      known.card ≤ (fitting ctx receipt.origin.primitive known raw reference).card + 10 ∧
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
       ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)) := by
  refine (measure_mono ?_).trans (public_fold_request_bytes_bound M program dummy allocated primitive
    size quota messages width 10 4690 _ ten_errors_byte_calibration)
  rintro w ⟨ctx, key, cut, receipt, prepared, reference, words, fixed, arity,
    ⟨parent, input, bound, computed, ringSize, lwe, bits, extended⟩, near, publicEq, wrong⟩
  have wbound : ctx.parameters.width.val ≤ 4 := by rw [fixed, width]
  exact ⟨ctx, key, cut, receipt, prepared, reference, words, fixed,
    original_key_switch_receipt_bytes receipt prepared parent input bound computed ringSize lwe bits extended wbound arity,
    near, publicEq, wrong⟩

/-- Every actual reconstruction receipt descends from the successful native
key-switch binding through the public-input, product and radix programs. -/
theorem reconstruction_binding_lineage {M : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (w : World) (reached : NativeGoldKeySwitchProgram.Reached M)
    (result : NativeGoldKeySwitchExtraction.Outcome M)
    (executed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (acc : ctx.front.input.accumulator.val.length ≤ 2048) (out : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21)
    {right : Context} (opening : NativeFinalPairedAvailability.ReconstructionOpening reached right) :
    (run (NativeGoldKeySwitchBinding.binding ctx.front.parent ctx.front.input) w).run.1 = some reached.product.front.bound ∧
    NativeTranscriptExtension.Extends reached.product.front.bound.parent right.transcript := by
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory w reached result executed
  let p := reached.product
  have front := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory w p.front p.ntt p.context _ native.front
  have table := NativeGoldKeySwitchTables.input_spec ctx.front.input p.front.table front.table
  have count : p.front.table.values.length ≤ 2048 := by
    rw [table.2.1, List.length_append, List.length_map, List.length_take]
    omega
  have input := NativeGoldKeySwitchInputFrames.program (NativeGoldKeySwitchPrefix.inputContext ctx.front p.front.bound
    p.front.table) single memory w p.front.work p.front.input front.input count (small 3)
  have product := NativeGoldKeySwitchProductFrames.program_lineage ctx.front single batch memory w p native.front acc out small
  have fields := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context native.context
  have throughProduct : NativeTranscriptExtension.Extends p.front.bound.parent reached.context.parent := by
    rw [fields.2.2.2.2.2.2.1]
    exact input.trans product.1
  have start := NativeGoldKeySwitchBindingFrames.binding ctx.front.parent ctx.front.input w p.front.bound front.bound acc out
  have radixFramed := NativeTranscriptFraming.of_extension framed (start.trans throughProduct)
  have source : reached.context.input.source.parameters.width.val ≤ 4 ∧
      reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [fields.2.1]
    exact small 3
  obtain ⟨receipt, member, _, rfl⟩ := opening
  exact ⟨front.bound, throughProduct.trans ((NativeGoldLinearReceiptFrames.radix_lineage reached.context single batch
    p.progress.memory w reached.radix reached.lookup native.radix radixFramed source).2 receipt member)⟩

/-- The native final-marker execution supplies the binding, its original
dimensions, and the reconstruction transcript lineage in the same world. -/
theorem pbs_reconstruction_ten_errors_bound (M V : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) :
    law {w | ∃ (ctx : Context) (key : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
      (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
      (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (verifier : NativeGoldPbsFinalMarker.Context V)
      (memory : V) (ready : NativeGoldPbsFinalMarker.Ready V) (reached : NativeGoldKeySwitchProgram.Reached V)
      (result : NativeGoldKeySwitchExtraction.Outcome V),
      let words := reached.product.front.table.values
      let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let known := recovered dummy ctx cut.decoded cut.source
      let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      ctx.parameters = allocated.parameters ∧ NativeGoldPbsFinalMarker.RoleBounds verifier ∧
      NativeGoldPbsFinalMarker.PublicBounds verifier ∧ ready.context.front.input.key.config.bits.val = 5 ∧
      (run (NativeGoldPbsFinalMarker.program verifier memory) w).run.1 = some (ready, .verification reached result) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached ctx ∧
      known.card ≤ (fitting ctx receipt.origin.primitive known raw reference).card + 10 ∧
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
       ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)) := by
  refine (measure_mono ?_).trans (original_key_switch_ten_errors_bound M program dummy allocated primitive size quota messages width)
  rintro w ⟨ctx, key, cut, receipt, prepared, reference, verifier, memory, ready, reached, result, fixed,
    roles, bounds, bits, executed, opening, near, eqn, wrong⟩
  have verified := NativeGoldPbsFinalMarker.verification_origin verifier memory w ready reached result executed
  have facts := NativeGoldPbsFinalMarker.prepare_facts verifier memory w ready verified.1 roles bounds
  obtain ⟨frames, bytes, valid, _⟩ := facts.1
  have framed : NativeTranscriptFraming.Framed ready.context.front.parent := ⟨frames, bytes, valid⟩
  have small (i : Fin 6) : (ready.context.front.input.parameters i).width.val ≤ 4 ∧
      (ready.context.front.input.parameters i).numVariables.val ≤ 21 := by
    rw [facts.2.2.2 i]
    exact NativeGoldPbsPrefixMarker.role_bounds verifier.prefixContext.bundle roles _
  obtain ⟨binding, extended⟩ := reconstruction_binding_lineage ready.context verifier.prefixContext.single
    verifier.prefixContext.batch ready.memory w reached result verified.2.1 framed facts.2.1.le facts.2.2.1.le small opening
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ w _ binding
  have n := counts.2.2.2.2.2.1
  have lwe := counts.2.2.2.2.2.2
  rw [facts.2.1] at n
  rw [facts.2.2.1] at lwe
  exact ⟨ctx, key, cut, receipt, prepared, reference, reached.product.front.table.values, fixed, fixed ▸ arity,
    ⟨_, _, _, binding, by omega, lwe.symm, bits, extended⟩, near, eqn, wrong⟩

/-- Some coefficient table represents the public words and agrees on more
than the specified number of whole columns at this particular checkpoint. -/
def PublicFitAbove {A : Type} {program : Program A} {w : World} {dummy : Digest} {ctx : Context}
    {key : InputIndexedOracle.Input} (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
    (origin : CacheBackedSingleOpening.Origin ctx) (words : List NativeFieldRepresentation.GoldWord) (limit : ℕ) : Prop :=
  let parameters := ctx.parameters
  let back := parameters.numVariables.val - parameters.leftVariables.val
  ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients ctx) (length : parameters.code.messageLength.val = 2^back)
    (shape : parameters.numVariables.val = parameters.leftVariables.val + back),
    limit < (fitting ctx origin.primitive (recovered dummy ctx cut.decoded cut.source)
      (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) coeff).card ∧
    let domain := GoldCommonSourceTable.domain parameters origin.primitive
    let table := RectangularMatrixResponse.extractTable domain origin.capacity (fun pos row => BlockEncoder.encode domain (coeff row) pos)
    QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table) =
      fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
        (FlatMatrixFold.index parameters.numVariables.val cell).val

theorem known_input_small_public_fit_cases {A Memory LeftMemory : Type}
    (program : Program A) (world : World) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (positive : (ctx.front.input.parameters 3).width.val ≠ 0)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts)
    (dummy : Digest) (allocated : Context) (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (early : InputIndexedOracle.Input)
    (first : NativeFinalPairedAvailability.AtCut program dummy world (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (leftReceipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := LeftMemory) program world
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (fixed : receipt.call.source.parameters = allocated.parameters)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (limit : ℕ) (far : ¬ PublicFitAbove first leftReceipt.origin reached.product.front.table.values limit) :
    ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
    NativeFinalPublicReconstruction.SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin ∨
    NativeFinalNoNearbyColumns.FailureAt dummy allocated allocatedOrigin.primitive program world first.read.position limit ∨
    (Finset.univ.image (nativeDraw early world)).card ≤ 7 := by
  classical
  by_cases coverage : ProgramReceiptCoverage.Bad program world
  · exact Or.inl coverage
  right
  by_cases collision : ProgramReceiptCollision.Bad program world
  · exact Or.inl collision
  right
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (run program world).run.2
  · exact Or.inl bad
  right
  by_cases enough : 8 ≤ (Finset.univ.image (nativeDraw early world)).card
  · have safe := fun failure => bad (NativeRootFamilyAudit.disagreement_implies_bad dummy world _
        ((OracleProgram.run_replay program).truthful world) failure)
    rw [show (fun a b : Digest => Fintype.decidablePiFintype a b) =
      NativeGoldColumnAuthentication.digestDecidableEq from Subsingleton.elim _ _] at safe
    let left := receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before
    let hits := nativeHits dummy left leftReceipt.origin.primitive first.decoded first.source leftReceipt.receipt.state
    have blocks : left.parameters.code.messageBlocks.val = 8 := by
      change receipt.call.source.parameters.code.messageBlocks.val = 8
      rw [fixed, messages]
    have bits := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2^NativeGoldBlockCode.logSize left.parameters.code = 2^5 from leftReceipt.size)
    have selected := NativeFinalPublicReconstruction.native_known_input_subset_reference (P := hits.card ≤ limit)
      program world ctx single batch memory reached result computed observed framed accumulator output positive
      receipt member dummy allocated allocatedOrigin early first leftReceipt fixed messages enough safe coverage collision
      (fun separated contained work view index hctx hlog hdraw fits equal => by
        obtain ⟨coeff, length, shape, exactFit, publicEq⟩ :=
          NativeFinalPublicReconstruction.public_input_fit_identifies_matching_support first leftReceipt _
            ⟨work, view, index, hctx, hlog, hdraw, fits, equal⟩ bits blocks enough separated contained
        by_contra! large
        exact far ⟨coeff, length, shape, exactFit ▸ large, publicEq⟩)
    rcases selected with confined | matrix | checkpoint | erasure
    · exact Or.inr (Or.inr (Or.inl ((NativeFinalNoNearbyColumns.event_congr _ world dummy left allocated fixed
        leftReceipt.origin.primitive allocatedOrigin.primitive limit).mp
          (NativeFinalNoNearbyColumns.accepted_matching_event first leftReceipt limit confined safe))))
    · exact Or.inl matrix
    · exact (bad checkpoint).elim
    · exact Or.inr (Or.inl erasure)
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- The actual known-input receipt must produce a sufficiently large public
fit, up to the byte-calibrated confinement and the verifier failure terms. -/
theorem known_input_small_public_fit_bound (M L : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (limit minimum : ℕ) (rate : ENNReal) (paid : NativeFinalNoNearbyColumns.rate limit ≤ (minimum : ENNReal) * rate) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      minimum ≤ key.length ∧ ¬ PublicFitAbove cut a.origin reached.product.front.table.values limit} ≤
      (((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * rate ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law))) := by
  have erasure := NativeFinalPublicReconstruction.subset_erasure_or_receipt_lifetime (Memory := M) program dummy allocated origin size messages width
  have checkpoint := NativeRootFamilyAudit.bad_le_charge dummy program
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated origin.primitive size messages width
  have confined := NativeFinalColumnWork.byte_lifetime_of_min_request_length program dummy allocated origin.primitive
    limit minimum size quota rate paid
  have sparse := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add erasure
    ((measure_union_le _ _).trans (add_le_add checkpoint ((measure_union_le _ _).trans
      (add_le_add matrix ((measure_union_le _ _).trans (add_le_add confined sparse))))))))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, computed, observed, framed, acc,
    out, pos, member, fixed, long, far⟩
  rcases known_input_small_public_fit_cases program w ctx single batch memory reached result computed observed framed
      acc out pos receipt member dummy allocated origin key cut a fixed messages limit far with
    coverage | collision | bad | failed | erased | small | few
  · exact Or.inl (Or.inr (Or.inl coverage))
  · exact Or.inl (Or.inr (Or.inr collision))
  · exact Or.inr (Or.inl bad)
  · exact Or.inr (Or.inr (Or.inl failed))
  · exact Or.inl (Or.inl erased)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cut.read.position, by simpa only [ScalarEquationWork.selectedBytes, cut.read.selected] using long, small⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cut.read.position, ?_⟩)))
    simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
      cut.read.selected, Option.elim_some] using few

theorem original_known_input_request_bytes {A M L : Type} (program : Program A) (w : World)
    (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result)
    (receipt : NativeGoldRelationOpenings.Receipt M) (member : receipt ∈ reached.product.front.input.receipts)
    (key : InputIndexedOracle.Input) (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
    (ringSize : ctx.front.input.key.config.n.val = 1024) (lwe : ctx.front.input.key.config.lwe.val = 728)
    (bits : ctx.front.input.key.config.bits.val = 5) (width : receipt.call.source.parameters.width.val ≤ 4)
    (arity : receipt.call.source.parameters.numVariables.val ≤ 21) : 4690 ≤ key.length := by
  let p := reached.product
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory w reached result computed
  have front := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory w p.front p.ntt p.context _ native.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front p.front.bound p.front.table
  have actual := NativeGoldKeySwitchInput.program_origin input single memory w p.front.work (.done p.front.input) front.input
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ w _ front.bound
  have table := NativeGoldKeySwitchTables.input_spec ctx.front.input p.front.table front.table
  have tableSize : input.table.values.length ≤ 2048 := by
    change p.front.table.values.length ≤ 2048
    rw [table.2.1, List.length_append, List.length_map, List.length_take]
    have acc := counts.2.2.2.2.2.1
    have out := counts.2.2.2.2.2.2
    omega
  have bound := NativeGoldKeySwitchInputFrames.binding input w p.front.work.bound actual.1 tableSize
  have sampled := NativeGoldKeySwitchInputFrames.compression (input.input.parameters 3).width input.fieldFuel
    (input.input.parameters 3).numVariables.val ⟨p.front.work.bound.parent, []⟩ w p.front.work.sampled actual.2.1
  have parent := (NativeGoldKeySwitchInputOpening.receipt_parent input single memory w p.front.work p.front.input actual.2.2.2 receipt member).1
  obtain ⟨_, completion, _, executed, _, _⟩ := a.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin _ a.choose a.fuel a.memory w a.work completion executed).prepared
  apply original_key_switch_receipt_bytes a prepared ctx.front.parent ctx.front.input p.front.bound front.bound ringSize lwe bits _ width arity
  change NativeTranscriptExtension.Extends p.front.bound.parent receipt.before
  rw [parent]
  exact bound.trans sampled

/-- Outside the charged events, the original known-input opening has a
public table fitting at least eighteen checkpoint columns. -/
theorem original_known_input_seventeen_bound (M L : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧ ¬ PublicFitAbove cut a.origin reached.product.front.table.values 17} ≤
      (((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law))) := by
  refine (measure_mono ?_).trans (known_input_small_public_fit_bound M L program dummy allocated origin size quota
    messages width 17 4690 _ ten_errors_byte_calibration)
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, computed, observed, framed,
    acc, out, pos, member, fixed, ringSize, lwe, bits, far⟩
  have bytes := original_known_input_request_bytes program w ctx single batch memory reached result computed receipt member
    key a ringSize lwe bits (by rw [fixed, width]) (fixed ▸ arity)
  exact ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, computed, observed, framed, acc, out,
    pos, member, fixed, bytes, far⟩

/-- Both openings recover the same public fitting support at a common root,
even if their queries, claimed values and literal oracle inputs differ. -/
theorem public_fit_shared_snapshot {A : Type} {program : Program A} {w : World} {dummy : Digest}
    {left right : Context} {early late : InputIndexedOracle.Input}
    (first : NativeFinalPairedAvailability.AtCut program dummy w left early)
    (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
    (a : CacheBackedSingleOpening.Origin left) (b : CacheBackedSingleOpening.Origin right)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (words : List NativeFieldRepresentation.GoldWord) (limit : ℕ) :
    PublicFitAbove first a words limit ↔ PublicFitAbove second b words limit := by
  obtain ⟨context, rootAt, source⟩ := NativeFinalPairedAvailability.shared_snapshot first second parameters root
  cases left
  rename_i lt lp ls lr lq lc lo lf
  cases right
  rename_i rt rp rs rr rq rc ro rf
  simp only at parameters
  cases parameters
  unfold PublicFitAbove fitting recovered SingleOpeningConcreteColumnFamily.source
  rw [← context, ← rootAt, ← source]
  rfl

/-- With at most 28 recovered columns, either the public-input read or the
reconstruction read is confined. Both use the same lifetime charge. -/
theorem key_switch_partial_checkpoint_bound (M L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (_cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (_a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (right : Context) (late : InputIndexedOracle.Input) (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w right late),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧
      (∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ right.parameters = allocated.parameters ∧
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root ∧
      (recovered dummy right second.decoded second.source).card ≤ 28 ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values} ≤
      (((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law))) := by
  have erasure := NativeFinalPublicReconstruction.subset_erasure_or_receipt_lifetime (Memory := M) program dummy allocated origin size messages width
  have checkpoint := NativeRootFamilyAudit.bad_le_charge dummy program
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated origin.primitive size messages width
  have confined := NativeFinalColumnWork.byte_lifetime_of_min_request_length program dummy allocated origin.primitive
    17 4690 size quota ((1 : ENNReal)/2^129) ten_errors_byte_calibration
  have sparse := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add erasure
    ((measure_union_le _ _).trans (add_le_add checkpoint ((measure_union_le _ _).trans
      (add_le_add matrix ((measure_union_le _ _).trans (add_le_add confined sparse))))))))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, partialSize, wrong⟩
  have leftWidth : receipt.call.source.parameters.width.val ≤ 4 := by rw [fixed, width]
  have rightWidth : right.parameters.width.val ≤ 4 := by rw [rightFixed, width]
  by_cases fit : PublicFitAbove cut a.origin reached.product.front.table.values 17
  · have same : (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).parameters = right.parameters :=
      fixed.trans rightFixed.symm
    obtain ⟨ref, _, _, large, publicEq⟩ := (public_fit_shared_snapshot cut second a.origin b.origin same root _ 17).mp fit
    obtain ⟨_, completion, _, executed, _, _⟩ := b.accepted
    have prepared := (NativeGoldPcsProgram.completed_origin right b.choose b.fuel b.memory w b.work completion executed).prepared
    have branches := public_fold_confinement_at_read second b prepared ref reached.product.front.table.values 10
      (rightFixed ▸ messages) (by dsimp only; omega) publicEq wrong
    rcases branches with bad | failed | limited | few
    · exact Or.inr (Or.inl bad)
    · exact Or.inr (Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program w dummy right allocated
        rightFixed b.origin.primitive origin.primitive).mp failed)))
    · obtain ⟨binding, extension⟩ := reconstruction_binding_lineage ctx single batch memory w reached result computed
        framed acc out small opening
      have long := original_key_switch_receipt_bytes b prepared ctx.front.parent ctx.front.input reached.product.front.bound
        binding ringSize lwe bits extension rightWidth (rightFixed ▸ arity)
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨second.read.position, ?_, ?_⟩)))
      · simpa only [ScalarEquationWork.selectedBytes, second.read.selected] using long
      · exact (NativeFinalNoNearbyColumns.event_congr _ w dummy right allocated rightFixed b.origin.primitive origin.primitive 17).mp limited
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨second.read.position, ?_⟩)))
      simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
        second.read.selected, Option.elim_some] using few
  · rcases known_input_small_public_fit_cases program w ctx single batch memory reached result computed observed framed acc
        out pos receipt member dummy allocated origin key cut a fixed messages 17 fit with coverage | collision | bad | failed | erased | limited | few
    · exact Or.inl (Or.inr (Or.inl coverage))
    · exact Or.inl (Or.inr (Or.inr collision))
    · exact Or.inr (Or.inl bad)
    · exact Or.inr (Or.inr (Or.inl failed))
    · exact Or.inl (Or.inl erased)
    · have long := original_known_input_request_bytes program w ctx single batch memory reached result computed receipt member
        key a ringSize lwe bits leftWidth (fixed ▸ arity)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cut.read.position, by simpa only [ScalarEquationWork.selectedBytes, cut.read.selected] using long, limited⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cut.read.position, ?_⟩)))
      simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
        cut.read.selected, Option.elim_some] using few

/-- All checkpoint sizes are covered outside four joint confinement events
at the original two reads. Each pair of support limits sums to 39. -/
theorem key_switch_joint_checkpoint_bound (M L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (_a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (right : Context) (late : InputIndexedOracle.Input) (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w right late),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧
      (∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ right.parameters = allocated.parameters ∧
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root ∧
      (∀ i : Fin 4, ¬ (NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w cut.read.position (18+i.val) ∧
        NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w second.read.position (21-i.val))) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values} ≤
      (((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law))) := by
  have erasure := NativeFinalPublicReconstruction.subset_erasure_or_receipt_lifetime (Memory := M) program dummy allocated origin size messages width
  have checkpoint := NativeRootFamilyAudit.bad_le_charge dummy program
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated origin.primitive size messages width
  have confined := NativeFinalColumnWork.byte_lifetime_of_min_request_length program dummy allocated origin.primitive
    17 4690 size quota ((1 : ENNReal)/2^129) ten_errors_byte_calibration
  have sparse := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add erasure
    ((measure_union_le _ _).trans (add_le_add checkpoint ((measure_union_le _ _).trans
      (add_le_add matrix ((measure_union_le _ _).trans (add_le_add confined sparse))))))))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, exclude, wrong⟩
  have available : (recovered dummy right second.decoded second.source).card ≤ 32 :=
    (Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans b.size)
  have same : (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).parameters = right.parameters :=
    fixed.trans rightFixed.symm
  obtain ⟨_, completion, _, executed, _, _⟩ := b.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin right b.choose b.fuel b.memory w b.work completion executed).prepared
  let earlier := fun j => NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w cut.read.position j
  let later := fun j => NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w second.read.position j
  let fits := fun j => PublicFitAbove cut a.origin reached.product.front.table.values j
  generalize targetEq : (w ∈ (_ ∪ _ : Set World)) = charged
  have leftCase (j : ℕ) (absent : ¬ fits j) : charged ∨ earlier j := by
    rcases known_input_small_public_fit_cases program w ctx single batch memory reached result computed observed framed acc
        out pos receipt member dummy allocated origin key cut a fixed messages j absent with coverage | collision | bad | failed | erased | limited | few
    · left; rw [← targetEq]; exact Or.inl (Or.inr (Or.inl coverage))
    · left; rw [← targetEq]; exact Or.inl (Or.inr (Or.inr collision))
    · left; rw [← targetEq]; exact Or.inr (Or.inl bad)
    · left; rw [← targetEq]; exact Or.inr (Or.inr (Or.inl failed))
    · left; rw [← targetEq]; exact Or.inl (Or.inl erased)
    · exact Or.inr limited
    · left; rw [← targetEq]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cut.read.position, ?_⟩)))
      simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
        cut.read.selected, Option.elim_some] using few
  have rightCase (j : ℕ) (upper : j ≤ 31) (present : fits j) : charged ∨ later (38-j) := by
    obtain ⟨ref, _, _, large, publicEq⟩ := (public_fit_shared_snapshot cut second a.origin b.origin same root _ j).mp present
    rcases public_fold_confinement_at_read second b prepared ref reached.product.front.table.values (31-j)
        (rightFixed ▸ messages) (by dsimp only; omega) publicEq wrong with bad | failed | limited | few
    · left; rw [← targetEq]; exact Or.inr (Or.inl bad)
    · left; rw [← targetEq]
      exact Or.inr (Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program w dummy right allocated
        rightFixed b.origin.primitive origin.primitive).mp failed)))
    · right
      rw [show 38-j = 7+(31-j) by omega]
      exact (NativeFinalNoNearbyColumns.event_congr _ w dummy right allocated rightFixed b.origin.primitive origin.primitive _).mp limited
    · left; rw [← targetEq]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨second.read.position, ?_⟩)))
      simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
        second.read.selected, Option.elim_some] using few
  by_contra unpaid
  have seed : fits 17 := by
    by_contra absent
    have hit := (leftCase 17 absent).resolve_left unpaid
    have long := original_known_input_request_bytes program w ctx single batch memory reached result computed receipt member
      key a ringSize lwe bits (by rw [fixed, width]) (fixed ▸ arity)
    apply unpaid
    rw [← targetEq]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cut.read.position, by simpa only [ScalarEquationWork.selectedBytes, cut.read.selected] using long, hit⟩)))
  have step (i : Fin 4) (prior : fits (17+i.val)) : fits (18+i.val) := by
    by_contra absent
    have bound := i.isLt
    have x := (leftCase _ absent).resolve_left unpaid
    have y := (rightCase _ (by omega) prior).resolve_left unpaid
    rw [show 38-(17+i.val) = 21-i.val by omega] at y
    exact exclude i ⟨x, y⟩
  have hit := (rightCase 21 (by decide) (step 3 (step 2 (step 1 (step 0 seed))))).resolve_left unpaid
  obtain ⟨binding, extension⟩ := reconstruction_binding_lineage ctx single batch memory w reached result computed
    framed acc out small opening
  have long := original_key_switch_receipt_bytes b prepared ctx.front.parent ctx.front.input reached.product.front.bound
    binding ringSize lwe bits extension (by rw [rightFixed, width]) (rightFixed ▸ arity)
  apply unpaid
  rw [← targetEq]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨second.read.position, by simpa only [ScalarEquationWork.selectedBytes, second.read.selected] using long, hit⟩)))

/-- Four possible pairs of confinement limits use one union bound over the
eligible successors of each earlier read. -/
theorem joint_checkpoint_pair_budget {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (cap : ℕ) (eligible : ℕ → ℕ → NativeIndexExposureRisk.Packet (Program A) A → Prop)
    (bounded : ∀ n w, (∑' offset, {other | eligible n offset (runPrefix (n+offset+1) program other).run}.indicator
      (fun _ => (1 : ENNReal)) w) ≤ cap) :
    law {w | ∃ (i : Fin 4) (n offset : ℕ), eligible n offset (runPrefix (n+offset+1) program w).run ∧
      NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w n (18+i.val) ∧
      NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w (n+offset+1) (21-i.val)} ≤
      4 * ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((cap : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  rw [Set.ofPred_exists]
  apply (measure_iUnion_le _).trans
  have each (i : Fin 4) := NativeFinalColumnWork.attacker_pair_bytes program dummy ctx primitive size quota
    (18+i.val) (21-i.val) cap (by have h := i.isLt; omega) eligible bounded
  exact (ENNReal.tsum_le_tsum each).trans_eq (by simp [tsum_fintype, nsmul_eq_mul])

/-- The public-input and reconstruction first reads may occur in either
order. Reversing them permutes the four joint limits, preserving the charge. -/
theorem ranked_key_switch_checkpoint_bound (M L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) (cap : ℕ)
    (eligible : ℕ → ℕ → NativeIndexExposureRisk.Packet (Program A) A → Prop) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (_a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (right : Context) (late : InputIndexedOracle.Input) (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w right late),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧
      (∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ right.parameters = allocated.parameters ∧
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root ∧
      (∃ n offset, ((cut.read.position = n ∧ second.read.position = n+offset+1) ∨
        (second.read.position = n ∧ cut.read.position = n+offset+1)) ∧
        NativeFinalColumnWork.rankedContinuation program n cap (eligible n) offset (runPrefix (n+offset+1) program w).run) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values} ≤
      ((((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)))) +
      4 * ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((cap : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  classical
  have rest := key_switch_joint_checkpoint_bound M L R program dummy allocated origin size quota messages width arity
  have pairs := joint_checkpoint_pair_budget program dummy allocated origin.primitive size quota cap
    (fun n => NativeFinalColumnWork.rankedContinuation program n cap (eligible n))
    (fun n => NativeFinalColumnWork.rankedContinuation_budget program n cap (eligible n))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add rest pairs))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, ⟨n, offset, order, ranked⟩, wrong⟩
  by_cases joint : ∃ i : Fin 4, NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w
      cut.read.position (18+i.val) ∧ NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w
        second.read.position (21-i.val)
  · right
    obtain ⟨i, x, y⟩ := joint
    rcases order with ⟨first, last⟩ | ⟨first, last⟩
    · exact ⟨i, n, offset, ranked, first ▸ x, last ▸ y⟩
    · let j : Fin 4 := ⟨3-i.val, by omega⟩
      have hi := i.isLt
      have aEq : 18+j.val = 21-i.val := by dsimp [j]; omega
      have bEq : 21-j.val = 18+i.val := by dsimp [j]; omega
      exact ⟨j, n, offset, ranked, by rw [aEq, ← first]; exact y, by rw [bEq, ← last]; exact x⟩
  · exact Or.inl ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
      computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
      rightFixed, root, fun i h => joint ⟨i,h⟩, wrong⟩

private theorem ranked_long_read {A : Type} (program : Program A) (w : World) (n offset minimum cap : ℕ)
    (long : minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix (n+offset+1) program w).run)
    (budget : ScalarLogWork.bytes (run program w).run.2 < cap * minimum) :
    NativeFinalColumnWork.rankedContinuation program n cap
      (fun _ packet => minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step packet)
      offset (runPrefix (n+offset+1) program w).run := by
  classical
  rw [NativeFinalColumnWork.rankedContinuation_at_prefix]
  refine ⟨long, ?_⟩
  by_contra! full
  have total := Nat.mul_le_mul_right minimum full
  rw [Finset.sum_mul] at total
  have charge := NativeFinalColumnWork.prefix_segment_selected_bytes_le program w (n+1) offset
  have historyPrefix := OracleProgramMachine.log_prefix_run (n+1+offset) program w
  rw [OracleProgramMachine.take_run] at historyPrefix
  have paid := ScalarLogWork.bytes_mono historyPrefix
  have within : cap * minimum ≤ ∑ j ∈ Finset.range offset, ScalarEquationWork.selectedBytes OracleProgramMachine.step
      (runPrefix (n+1+j) program w).run := by
    apply total.trans
    apply Finset.sum_le_sum
    intro j _
    rw [Nat.add_right_comm n 1 j]
    split <;> simp_all only [one_mul, zero_mul, Nat.zero_le]
  omega

/-- The actual byte counter bounds the number of eligible first reads.
This includes distinct prequeried keys in either chronological order. -/
theorem byte_bounded_key_switch_checkpoint_bound (M L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) (cap : ℕ) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (_a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (right : Context) (late : InputIndexedOracle.Input) (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w right late),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧
      (∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ right.parameters = allocated.parameters ∧
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root ∧
      cut.read.position ≠ second.read.position ∧ ScalarLogWork.bytes (run program w).run.2 < cap * 4690 ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values} ≤
      ((((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)))) +
      4 * ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((cap : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  let eligible := fun (_ _ : ℕ) (packet : NativeIndexExposureRisk.Packet (Program A) A) =>
    4690 ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step packet
  refine (measure_mono ?_).trans (ranked_key_switch_checkpoint_bound M L R program dummy allocated origin size quota
    messages width arity cap eligible)
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, different, budget, wrong⟩
  refine ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, ?_, wrong⟩
  rcases lt_or_gt_of_ne different with forward | backward
  · obtain ⟨offset, h⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt forward)
    have time : second.read.position = cut.read.position + offset + 1 := by omega
    refine ⟨cut.read.position, offset, Or.inl ⟨rfl,time⟩, ranked_long_read program w _ _ _ cap ?_ budget⟩
    obtain ⟨_, completion, _, executed, _, _⟩ := b.accepted
    have prepared := (NativeGoldPcsProgram.completed_origin right b.choose b.fuel b.memory w b.work completion executed).prepared
    obtain ⟨binding, extension⟩ := reconstruction_binding_lineage ctx single batch memory w reached result computed framed acc out small opening
    have long := original_key_switch_receipt_bytes b prepared ctx.front.parent ctx.front.input reached.product.front.bound
      binding ringSize lwe bits extension (by rw [rightFixed, width]) (rightFixed ▸ arity)
    simpa only [← time, ScalarEquationWork.selectedBytes, second.read.selected] using long
  · obtain ⟨offset, h⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt backward)
    have time : cut.read.position = second.read.position + offset + 1 := by omega
    refine ⟨second.read.position, offset, Or.inr ⟨rfl,time⟩, ranked_long_read program w _ _ _ cap ?_ budget⟩
    have long := original_known_input_request_bytes program w ctx single batch memory reached result computed receipt member
      key a ringSize lwe bits (by rw [fixed, width]) (fixed ▸ arity)
    simpa only [← time, ScalarEquationWork.selectedBytes, cut.read.selected] using long

theorem unique_large_competing_fit (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (NativeGoldSingleCandidateSeparation.Position ctx)) (raw : NativeFinalNoNearbyColumns.Raw ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (available : known.card ≤ 32)
    (reference first second : NativeFinalNoNearbyColumns.Coefficients ctx)
    (base : 18 ≤ (fitting ctx primitive known raw reference).card)
    (left : 18 ≤ (fitting ctx primitive known raw first).card)
    (right : 18 ≤ (fitting ctx primitive known raw second).card)
    (differentLeft : first ≠ reference) (differentRight : second ≠ reference) :
    first = second := by
  by_contra different
  have ceiling := NativeFinalNoNearbyColumns.three_fitting_supports_total ctx primitive known raw reference
    first second messages differentLeft.symm differentRight (fun same => different same.symm)
  omega

/-- Select a large competing fit using only the recovered source and the public table. -/
noncomputable def selectLargeCompetitor (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (NativeGoldSingleCandidateSeparation.Position ctx)) (raw : NativeFinalNoNearbyColumns.Raw ctx)
    (reference : NativeFinalNoNearbyColumns.Coefficients ctx) : Option (NativeFinalNoNearbyColumns.Coefficients ctx) :=
  open scoped Classical in
  if h : ∃ candidate, candidate ≠ reference ∧ 18 ≤ (fitting ctx primitive known raw candidate).card
    then some h.choose else none

theorem large_competing_fit_preselected (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (NativeGoldSingleCandidateSeparation.Position ctx)) (raw : NativeFinalNoNearbyColumns.Raw ctx)
    (reference candidate : NativeFinalNoNearbyColumns.Coefficients ctx)
    (apart : candidate ≠ reference) (large : 18 ≤ (fitting ctx primitive known raw candidate).card)
    (unique : ∀ other, other ≠ reference → 18 ≤ (fitting ctx primitive known raw other).card → candidate = other) :
    selectLargeCompetitor ctx primitive known raw reference = some candidate := by
  classical
  have found : ∃ other, other ≠ reference ∧ 18 ≤ (fitting ctx primitive known raw other).card :=
    ⟨candidate, apart, large⟩
  rw [selectLargeCompetitor, dite_eq_left found, ← unique found.choose found.choose_spec.1 found.choose_spec.2]

/-- Wrong dense reconstructions either pay the 17-column test or use the unique large competitor. -/
theorem wrong_fold_large_competitor {A M : Type} {program : Program A} {w : World} {dummy : Digest}
    {ctx : Context} {key : InputIndexedOracle.Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (prepared : (run ctx.prefix w).run.1 = .prepared receipt.work)
    (reference : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord)
    (blocks : ctx.parameters.code.messageBlocks.val = 8)
    (near : let known := recovered dummy ctx cut.decoded cut.source
      18 ≤ (fitting ctx receipt.origin.primitive known
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) reference).card)
    (publicEq : let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx w receipt.work prepared
      let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
      let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
        (fun pos row => BlockEncoder.encode domain (reference row) pos)
      QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source ctx.parameters _ geometry.2 table) =
        fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val)
    (dense : 8 ≤ (Finset.univ.image (nativeDraw key w)).card)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold ctx words) :
    let known := recovered dummy ctx cut.decoded cut.source
    let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
    let hits := nativeHits dummy ctx receipt.origin.primitive cut.decoded cut.source receipt.receipt.state
    NativeRootFamilyLifetime.Bad dummy (run program w).run.2 ∨
    NativeFinalMatrixSeparation.Failure dummy ctx receipt.origin.primitive program w ∨
    NativeFinalNoNearbyColumns.FailureAt dummy ctx receipt.origin.primitive program w cut.read.position 17 ∨
    ∃ competitor, competitor ≠ reference ∧ 18 ≤ (fitting ctx receipt.origin.primitive known raw competitor).card ∧
      hits = fitting ctx receipt.origin.primitive known raw competitor ∧
      selectLargeCompetitor ctx receipt.origin.primitive known raw reference = some competitor ∧
      ∀ index, Fin.cast receipt.size.symm (nativeDraw key w index) ∈ fitting ctx receipt.origin.primitive known raw competitor := by
  dsimp only
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (run program w).run.2
  · exact Or.inl bad
  right
  have safe := fun failure => bad (NativeRootFamilyAudit.disagreement_implies_bad dummy w _
    ((OracleProgram.run_replay program).truthful w) failure)
  rw [show (fun a b : Digest => Fintype.decidablePiFintype a b) =
    NativeGoldColumnAuthentication.digestDecidableEq from Subsingleton.elim _ _] at safe
  rcases NativeFinalNoNearbyColumns.native_separation_or_failure cut receipt with matrix | failed | separated
  · exact Or.inl matrix
  · exact (bad failed).elim
  right
  let known := recovered dummy ctx cut.decoded cut.source
  let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
  let hits := nativeHits dummy ctx receipt.origin.primitive cut.decoded cut.source receipt.receipt.state
  by_cases small : hits.card ≤ 17
  · exact Or.inl (NativeFinalNoNearbyColumns.accepted_matching_event cut receipt (17) small safe)
  right
  have many : 18 ≤ hits.card := by omega
  have enough : ctx.parameters.code.messageBlocks.val ≤ hits.card := by rw [blocks]; omega
  obtain ⟨index, fit⟩ := NativeFinalNoNearbyColumns.matching_fits ctx receipt.origin.primitive known raw
    (SingleOpeningRecoveredMatrix.random ctx receipt.receipt.state) _ separated enough
  let coeff := ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive)
    known raw index
  change hits = fitting ctx receipt.origin.primitive known raw coeff at fit
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy ctx w receipt.work receipt.origin _
      receipt.choose receipt.fuel receipt.memory receipt.accepted ((OracleProgram.run_replay program).truthful w) with available | failed
  swap
  · exact (bad failed).elim
  obtain ⟨view⟩ := available
  have inside := NativeFinalNoNearbyColumns.view_draws_matching cut receipt view safe
  have bits := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (show 2^NativeGoldBlockCode.logSize ctx.parameters.code = 2^5 from receipt.size)
  have apart : coeff ≠ reference := by
    intro same
    rw [same] at fit
    apply wrong
    apply NativeFinalPublicReconstruction.public_fold_of_fitting_coefficients cut receipt view reference words
      (fun j => fit ▸ inside j) _ publicEq
    rw [blocks, NativeFinalPublicReconstruction.view_support receipt view bits]
    exact dense
  have capacity : known.card ≤ 32 :=
    (Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans receipt.size)
  have large : 18 ≤ (fitting ctx receipt.origin.primitive known raw coeff).card := fit ▸ many
  refine ⟨coeff, apart, large, fit, large_competing_fit_preselected ctx receipt.origin.primitive known raw reference
    coeff apart large (fun other different big => unique_large_competing_fit ctx receipt.origin.primitive known raw blocks
      capacity reference coeff other near large big apart different), ?_⟩
  intro index
  rw [NativeFinalPublicReconstruction.view_raw_draw receipt view bits]
  exact fit ▸ inside (Fin.cast receipt.quota.symm index)



theorem public_fold_of_fitting_overlap {A M : Type}
    {program : Program A} {world : World} {dummy : Digest} {key : InputIndexedOracle.Input} {pcs : Context}
    (cut : NativeFinalPairedAvailability.AtCut program dummy world pcs key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program world pcs key)
    (view : SingleOpeningRectangularAcceptance.View dummy pcs world receipt.work
      (run program world).run.2 receipt.origin)
    (coeff : NativeFinalNoNearbyColumns.Coefficients pcs)
    (words : List NativeFieldRepresentation.GoldWord)
    (covered : pcs.parameters.code.messageBlocks.val ≤
      (fitting pcs receipt.origin.primitive (recovered dummy pcs cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy pcs cut.decoded cut.source) coeff ∩ Finset.univ.image view.draw).card) :
    let parameters := pcs.parameters
    let back := parameters.numVariables.val - parameters.leftVariables.val
    let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
    let domain := GoldCommonSourceTable.domain parameters receipt.origin.primitive
    let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
      (fun position row => BlockEncoder.encode domain (coeff row) position)
    QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source parameters back geometry.2 table) =
      (fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
        (FlatMatrixFold.index parameters.numVariables.val cell).val) →
    NativeFinalPublicReconstruction.PublicFold pcs words := by
  intro parameters back geometry domain table publicTable
  let fitting := NativeFinalNoNearbyColumns.fitting pcs receipt.origin.primitive
    (NativeFinalNoNearbyColumns.recovered dummy pcs cut.decoded cut.source)
    (SingleOpeningConcreteColumnFamily.source dummy pcs cut.decoded cut.source) coeff
  obtain ⟨viewContext, viewLog⟩ := NativeFinalNoNearbyColumns.view_snapshot cut receipt view
  have sameRaw := SingleOpeningSelectedWord.prepared_word dummy view.context pcs world receipt.work
    view.prepared receipt.origin view.log
  rw [viewContext, viewLog, ← cut.rootAt] at sameRaw
  have claim := NativeGoldSingleCandidateSeparation.claim_eq_of_fitting_draws view fitting coeff
    (fun position member row => by
      rw [viewContext, viewLog, sameRaw]
      exact ((NativeFinalNoNearbyColumns.mem_fitting pcs receipt.origin.primitive _ _ coeff position).mp member).2 row)
    covered
  obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared pcs world receipt.work view.prepared
  refine ⟨actual, read, ?_⟩
  have folded := QueryRectangularNativeMeaning.fold_source_arity parameters pcs.query back actual read
    geometry.2 geometry.1 table
  rw [SingleOpeningFixedResponseData.left_native pcs world receipt.work view.prepared,
    SingleOpeningFixedResponseData.right_native pcs world receipt.work view.prepared] at folded
  rw [← NativeGoldSingleSourceMeaning.claimed_words pcs world receipt.work view.prepared, ← publicTable, folded]
  exact congrArg List.ofFn claim


/-- Repeated adaptive requests against a support fixed before each read incur one charge per observation. -/
theorem large_selected_support_lifetime {A : Type} (program : Program A)
    (support : NativeIndexExposureRisk.Packet (Program A) A → InputIndexedOracle.Input → Finset (Fin 32)) :
    law {w | ∃ position, NativeFinalColumnOverlapLifetime.firstReadPacketTest (fun packet key draw =>
      25 ≤ (support packet key).card ∧ ((support packet key) ∩ Finset.univ.image draw).card ≤ 7)
      (runPrefix position program w).run w} ≤
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  classical
  apply NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime
  intro packet key
  by_cases large : 25 ≤ (support packet key).card
  · obtain ⟨subset, included, size⟩ := Finset.exists_subset_card_eq large
    have bound := ColumnOpening.too_few_known_draws_le subset 7 128 (by omega)
    apply (prEvent_mono _ _ _ (fun draw h => (Finset.card_le_card
      (Finset.inter_subset_inter_right included)).trans h.2)).trans (bound.trans ?_)
    rw [size, ColumnOpening.missBound, Fintype.card_fin]
    have rational : (Nat.choose 25 7 : NNReal) * ((14 : NNReal)/32)^128 ≤ 1/2^133 := by
      rw [← NNReal.coe_le_coe]
      norm_num [show Nat.choose 25 7 = 480700 by decide +kernel]
    simpa only [Nat.reduceSub, Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_div (by positivity : (32 : NNReal) ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^133 ≠ 0)] using ENNReal.coe_le_coe.mpr rational
  · simp only [large, false_and, prEvent_false, zero_le]

/-- A long reconstruction request pays for a 24-column support out of its logged input bytes. -/
theorem long_selected_support_lifetime {A : Type} (program : Program A)
    (support : NativeIndexExposureRisk.Packet (Program A) A → InputIndexedOracle.Input → Finset (Fin 32)) :
    law {w | ∃ position, NativeFinalColumnOverlapLifetime.firstReadPacketTest (fun packet key draw =>
      4690 ≤ key.length ∧ 24 ≤ (support packet key).card ∧ ((support packet key) ∩ Finset.univ.image draw).card ≤ 7)
      (runPrefix position program w).run w} ≤
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  classical
  apply (NativeFinalColumnOverlapLifetime.first_read_packet_test_score program _ (fun _ key =>
    (key.length : ENNReal) * (1/2^133)) ?_).trans
  · apply lintegral_mono
    intro w
    have same (position : ℕ) :
        (CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program w).run).elim 0
          (fun key => (key.length : ENNReal) * (1/2^133)) =
        (ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix position program w).run : ENNReal) * (1/2^133) := by
      unfold ScalarEquationWork.selectedBytes
      cases CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program w).run <;> simp
    simp_rw [same]
    rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes]
    exact mul_le_mul' (ScalarLogWork.program_bytes program w) le_rfl
  · intro packet key
    by_cases long : 4690 ≤ key.length
    · by_cases large : 24 ≤ (support packet key).card
      · obtain ⟨subset, included, size⟩ := Finset.exists_subset_card_eq large
        have bound := ColumnOpening.too_few_known_draws_le subset 7 128 (by omega)
        apply (prEvent_mono _ _ _ (fun draw h => (Finset.card_le_card
          (Finset.inter_subset_inter_right included)).trans h.2.2)).trans (bound.trans ?_)
        rw [size, ColumnOpening.missBound, Fintype.card_fin]
        apply le_trans _ (mul_le_mul' (show (4690 : ENNReal) ≤ key.length by exact_mod_cast long) le_rfl)
        have rational : (Nat.choose 24 7 : NNReal) * ((15 : NNReal)/32)^128 ≤ 4690 * (1/2^133) := by
          rw [← NNReal.coe_le_coe]
          norm_num [show Nat.choose 24 7 = 346104 by decide +kernel]
        simpa only [Nat.reduceSub, Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
          ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_div (by positivity : (32 : NNReal) ≠ 0),
          ENNReal.coe_div (by positivity : (2 : NNReal)^133 ≠ 0)] using ENNReal.coe_le_coe.mpr rational
      · simp [large]
    · simp [long]


/-- Translate the support intersection from the accepted rectangular view to the native 32-column draw. -/
theorem fitting_view_overlap {A M : Type} {program : Program A} {w : World} {dummy : Digest}
    {key : InputIndexedOracle.Input} {ctx : Context}
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx w receipt.work (run program w).run.2 receipt.origin)
    (support : Finset (NativeGoldSingleCandidateSeparation.Position ctx)) :
    ((support.map (finCongr receipt.size).toEmbedding) ∩ Finset.univ.image (nativeDraw key w)).card =
      (support ∩ Finset.univ.image view.draw).card := by
  have bits := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (show 2^NativeGoldBlockCode.logSize ctx.parameters.code = 2^5 from receipt.size)
  let e := finCongr receipt.size
  let d := finCongr receipt.quota.symm
  have same : (Finset.univ.image view.draw).map e.toEmbedding = Finset.univ.image (nativeDraw key w) := by
    rw [NativeFinalPublicReconstruction.view_raw_draw receipt view bits, Finset.map_eq_image, Finset.image_image]
    change Finset.univ.image (e ∘ view.draw) = Finset.univ.image ((e ∘ view.draw) ∘ d)
    rw [← Finset.image_image (f := (d : Fin 128 → _)) (g := (e ∘ view.draw)), Finset.image_univ_equiv]
  rw [← same, ← Finset.map_inter, Finset.card_map]


private theorem checkpoint_failure_mono {A : Type} {program : Program A} {dummy : Digest} {ctx : Context}
    {primitive : GoldCommonSourceTable.Primitive ctx.parameters} {world : World} {position low high : ℕ}
    (le : low ≤ high) (tested : NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program world position low) :
    NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program world position high := by
  unfold NativeFinalNoNearbyColumns.FailureAt NativeFinalNoNearbyColumns.event at tested ⊢
  cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (runPrefix position program world).run with
  | none => simp [chosen] at tested
  | some view =>
    cases found : SingleOpeningFirstFieldSource.recover dummy (runPrefix position program world).run.2 view.field with
    | none => simp [chosen, found] at tested
    | some source =>
      simp only [chosen, found] at tested ⊢
      obtain ⟨fuel, result⟩ := tested
      refine ⟨fuel, ?_⟩
      unfold SingleOpeningFieldColumnLaw.event at result ⊢
      cases draws : NativeIndexFirstReadLaw.values (NativeGoldBlockCode.logSize ctx.parameters.code)
        (view.column.index.request ctx.transcript.profile).transcript view.column.index.label
        view.column.index.domain view.column.index.count world with
      | none => simp [draws] at result
      | some draw =>
        simp only [draws, Option.elim_some] at result ⊢
        exact ⟨result.1, result.2.1.trans le, result.2.2⟩

open ProbabilityTheory in
/-- Charge all affordable confinement limits at a single read through the largest affordable limit. -/
theorem affordable_confinement_lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (price : ENNReal) :
    law {w | ∃ position, ∃ limit ≤ 21,
      NativeFinalNoNearbyColumns.rate limit ≤
        (ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix position program w).run : ENNReal) * price ∧
      NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w position limit} ≤
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * price ∂law := by
  classical
  let bytes := ScalarEquationWork.selectedBytes (OracleProgramMachine.step (A := A))
  let charge := fun packet => (bytes packet : ENNReal) * price
  let trace := fun position w => (runPrefix position program w).run
  let sliced := fun position => {w | ∃ limit ≤ 21, NativeFinalNoNearbyColumns.rate limit ≤ charge (trace position w) ∧
    NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w position limit}
  have condBound (position : ℕ) (w : World) :
      (law[|{other | trace position other = trace position w}]) (sliced position) ≤ charge (trace position w) := by
    let allowed := (Finset.range 22).filter fun limit => NativeFinalNoNearbyColumns.rate limit ≤ charge (trace position w)
    have present : 0 ∈ allowed := Finset.mem_filter.mpr ⟨by decide, by simp [NativeFinalNoNearbyColumns.rate]⟩
    let top := allowed.max' ⟨0,present⟩
    have paid := (Finset.mem_filter.mp (allowed.max'_mem ⟨0,present⟩)).2
    have fiber := NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) w
      (fun other => other ∈ sliced position)
      (fun other => ∃ limit ∈ allowed, NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program other position limit) (by
        intro other same
        change trace position other = trace position w at same
        simp only [sliced, Set.mem_ofPred_eq, same, allowed, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨n, small, cost, hit⟩
          exact ⟨n, ⟨small,cost⟩, hit⟩
        · rintro ⟨n, ⟨small,cost⟩, hit⟩
          exact ⟨n,small,cost,hit⟩)
    rw [show (law[|{other | trace position other = trace position w}]) (sliced position) = _ from fiber]
    apply (measure_mono (t := {v | NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program v position top}) ?_).trans
    · apply (NativeFinalNoNearbyColumns.conditional_score program dummy ctx primitive top size quota position w).trans
      cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (runPrefix position program w).run <;>
        simp only [NativeFinalNoNearbyColumns.score, chosen, Option.elim_none, Option.elim_some, zero_le]
      exact paid
    · rintro other ⟨n, member, hit⟩
      exact checkpoint_failure_mono (allowed.le_max' n member) hit
  change law {w | ∃ position, w ∈ sliced position} ≤ _
  rw [show {w | ∃ position, w ∈ sliced position} = ⋃ position, sliced position by ext; simp]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (fun position => OracleFiberOuterBound.score_bound
    (OracleProgram.prefix_replay position program) _ charge (condBound position))).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) charge).aemeasurable)]
  apply lintegral_mono
  intro w
  change (∑' position : ℕ, (bytes (trace position w) : ENNReal) * price) ≤ _
  rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes]
  exact mul_le_mul' (ScalarLogWork.program_bytes program w) le_rfl


/-- A table fits a continuation when every column in its quoted draw fits the recovered source. -/
def compatibleTableFit (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (known : Finset (NativeGoldSingleCandidateSeparation.Position ctx)) (raw : NativeFinalNoNearbyColumns.Raw ctx)
    (history : List Observation) (key : InputIndexedOracle.Input) (coeff : NativeFinalNoNearbyColumns.Coefficients ctx) : Prop :=
  ∃ later : List Observation, history.Sublist later ∧ ∃ target : Fin 1024 → InputIndexedOracle.Byte,
    NativeFinalBackwardQuote.ObservedQuoteAgrees later key target ∧
    ∀ i, Fin.cast size.symm (NativeIndexRequest.typedDraws 5 128 target i) ∈ fitting ctx primitive known raw coeff

noncomputable def compatibleTableSelection (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (known : Finset (NativeGoldSingleCandidateSeparation.Position ctx)) (raw : NativeFinalNoNearbyColumns.Raw ctx)
    (history : List Observation) (key : InputIndexedOracle.Input) : Option (NativeFinalNoNearbyColumns.Coefficients ctx) :=
  open scoped Classical in
  if h : ∃ coeff, compatibleTableFit ctx primitive size known raw history key coeff then some h.choose else none

/-- A wrong fold against a selected public table visits at most seven of that table's fitting columns. -/
theorem wrong_selected_public_overlap {A M : Type} {program : Program A} {w : World} {dummy : Digest}
    {key early : InputIndexedOracle.Input} {ctx : Context}
    (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx w receipt.work (run program w).run.2 receipt.origin)
    (history : List Observation) (words : List NativeFieldRepresentation.GoldWord)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold ctx words) :
    let known := recovered dummy ctx cut.decoded cut.source
    let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
    let back := ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val
    ∀ coeff (length : ctx.parameters.code.messageLength.val = 2^back)
      (shape : ctx.parameters.numVariables.val = ctx.parameters.leftVariables.val + back),
      compatibleTableSelection ctx receipt.origin.primitive receipt.size known raw history early = some coeff →
      (let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
       let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity (fun p row => BlockEncoder.encode domain (coeff row) p)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) →
      (fitting ctx receipt.origin.primitive known raw coeff ∩ Finset.univ.image view.draw).card ≤ 7 := by
  intro known raw back coeff length shape _ publicEq
  by_contra! many
  apply wrong
  apply public_fold_of_fitting_overlap cut receipt view coeff words _ publicEq
  rw [messages]
  exact many

/-- Recover the marked public-input key and its fitting columns before drawing the reconstruction indices. -/
noncomputable def markedTableSupport (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (history : List Observation) (late : InputIndexedOracle.Input) : Finset (Fin 32) :=
  (do
    let early ← NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker late
    let decoded ← SingleOpeningChallengeLink.parse late
    let log ← SingleOpeningFirstFieldSource.recover dummy history decoded.field
    let known := recovered dummy ctx decoded log
    let raw := SingleOpeningConcreteColumnFamily.source dummy ctx decoded log
    let coeff ← compatibleTableSelection ctx primitive size known raw history early
    pure ((fitting ctx primitive known raw coeff).map (finCongr size).toEmbedding)).getD ∅

theorem marked_table_overlap_lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (origin : CacheBackedSingleOpening.Origin ctx) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) :
    law {w | ∃ (early late : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx late) (coeff : NativeFinalNoNearbyColumns.Coefficients ctx),
      let support := fitting ctx origin.primitive (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) coeff
      NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker late = some early ∧
      compatibleTableSelection ctx origin.primitive size (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source)
        (runPrefix cut.read.position program w).run.2 early = some coeff ∧
      25 ≤ support.card ∧ ((support.map (finCongr size).toEmbedding) ∩ Finset.univ.image (nativeDraw late w)).card ≤ 7} ≤
      ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  apply (measure_mono ?_).trans (large_selected_support_lifetime program
    (fun packet key => markedTableSupport dummy ctx origin.primitive size packet.2 key))
  rintro w ⟨early, late, cut, coeff, marked, selected, large, overlap⟩
  refine ⟨cut.read.position, ?_⟩
  simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, cut.read.selected, Option.elim_some,
    markedTableSupport, marked, cut.parsed, cut.frozen, selected, Option.bind_eq_bind, Option.bind_some,
    pure, Option.getD_some, Finset.card_map]
  exact ⟨large, overlap⟩

/-- Byte accounting for the marked reconstruction selector at a long first read. -/
theorem long_marked_table_overlap_lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (origin : CacheBackedSingleOpening.Origin ctx) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) :
    law {w | ∃ (early late : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx late) (coeff : NativeFinalNoNearbyColumns.Coefficients ctx),
      let support := fitting ctx origin.primitive (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) coeff
      NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker late = some early ∧
      compatibleTableSelection ctx origin.primitive size (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source)
        (runPrefix cut.read.position program w).run.2 early = some coeff ∧
      4690 ≤ late.length ∧ 24 ≤ support.card ∧ ((support.map (finCongr size).toEmbedding) ∩ Finset.univ.image (nativeDraw late w)).card ≤ 7} ≤
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  apply (measure_mono ?_).trans (long_selected_support_lifetime program
    (fun packet key => markedTableSupport dummy ctx origin.primitive size packet.2 key))
  rintro w ⟨early, late, cut, coeff, marked, selected, long, large, overlap⟩
  refine ⟨cut.read.position, ?_⟩
  simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, cut.read.selected, Option.elim_some,
    markedTableSupport, marked, cut.parsed, cut.frozen, selected, Option.bind_eq_bind, Option.bind_some,
    pure, Option.getD_some, Finset.card_map]
  exact ⟨long, large, overlap⟩

/-- A wrong public fold limits the overlap with the native first-read draw. -/
theorem wrong_selected_native_overlap {A M : Type} {program : Program A} {w : World} {dummy : Digest}
    {key early : InputIndexedOracle.Input} {ctx : Context}
    (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx w receipt.work (run program w).run.2 receipt.origin)
    (history : List Observation) (words : List NativeFieldRepresentation.GoldWord)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (wrong : ¬ NativeFinalPublicReconstruction.PublicFold ctx words) :
    let known := recovered dummy ctx cut.decoded cut.source
    let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
    let back := ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val
    ∀ coeff (length : ctx.parameters.code.messageLength.val = 2^back)
      (shape : ctx.parameters.numVariables.val = ctx.parameters.leftVariables.val + back),
      compatibleTableSelection ctx receipt.origin.primitive receipt.size known raw history early = some coeff →
      (let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
       let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity (fun p row => BlockEncoder.encode domain (coeff row) p)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) →
      (((fitting ctx receipt.origin.primitive known raw coeff).map (finCongr receipt.size).toEmbedding) ∩ Finset.univ.image (nativeDraw key w)).card ≤ 7 := by
  intro known raw back coeff length shape selected publicEq
  rw [fitting_view_overlap receipt view]
  exact wrong_selected_public_overlap cut receipt view history words messages wrong coeff length shape selected publicEq

/-- Charge an accepted wrong public fold to bytes when its selected public table fits 24 columns. -/
theorem long_marked_wrong_fold_lifetime {A M : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (origin : CacheBackedSingleOpening.Origin ctx) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8) :
    law {w | ∃ (early late : InputIndexedOracle.Input) (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx late)
      (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w ctx late)
      (coeff : NativeFinalNoNearbyColumns.Coefficients ctx) (words : List NativeFieldRepresentation.GoldWord),
      let known := recovered dummy ctx cut.decoded cut.source
      let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
      let back := ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val
      ∃ (length : ctx.parameters.code.messageLength.val = 2^back)
        (shape : ctx.parameters.numVariables.val = ctx.parameters.leftVariables.val + back),
        NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker late = some early ∧
        compatibleTableSelection ctx receipt.origin.primitive size known raw (runPrefix cut.read.position program w).run.2 early = some coeff ∧
        4690 ≤ late.length ∧ 24 ≤ (fitting ctx receipt.origin.primitive known raw coeff).card ∧
        (let domain := GoldCommonSourceTable.domain ctx.parameters receipt.origin.primitive
         let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity (fun p row => BlockEncoder.encode domain (coeff row) p)
         QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length table)) =
          (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
            (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
        ¬ NativeFinalPublicReconstruction.PublicFold ctx words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  apply (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (NativeRootFamilyAudit.bad_le_charge dummy program) (long_marked_table_overlap_lifetime program dummy ctx origin size)))
  rintro w ⟨early, late, cut, receipt, coeff, words, length, shape, marked, selected, long, large, publicEq, wrong⟩
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy ctx w receipt.work receipt.origin _
      receipt.choose receipt.fuel receipt.memory receipt.accepted ((OracleProgram.run_replay program).truthful w) with available | bad
  · obtain ⟨view⟩ := available
    right
    refine ⟨early, late, cut, coeff, marked, selected, long, large, ?_⟩
    exact wrong_selected_native_overlap cut receipt view _ words messages wrong coeff length shape selected publicEq
  · exact Or.inl bad


/-- A verified public-input fit supplies a table to the selector at every truthful prefix. -/
theorem public_input_compatible_selection {A : Type} {program : Program A} {w : World} {dummy : Digest}
    {key : InputIndexedOracle.Input} {ctx : Context} {cut : NativeFinalPairedAvailability.AtCut program dummy w ctx key}
    {origin : CacheBackedSingleOpening.Origin ctx} {size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32}
    {quota : ctx.parameters.queries.val = 128} {words : List NativeFieldRepresentation.GoldWord}
    (certificate : NativeFinalPublicReconstruction.PublicInputSubsetFit program w dummy key ctx cut origin size quota words)
    (history : List Observation) (truthful : ObservationReplay.Agrees w history) :
    let known := recovered dummy ctx cut.decoded cut.source
    let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
    let back := ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val
    ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients ctx) (length : ctx.parameters.code.messageLength.val = 2^back)
      (shape : ctx.parameters.numVariables.val = ctx.parameters.leftVariables.val + back),
      (Finset.univ.image (nativeDraw key w)).card ≤ (fitting ctx origin.primitive known raw coeff).card ∧
      compatibleTableFit ctx origin.primitive size known raw history key coeff ∧
      (let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
       let table := RectangularMatrixResponse.extractTable domain origin.capacity (fun p row => BlockEncoder.encode domain (coeff row) p)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ∃ selected, compatibleTableSelection ctx origin.primitive size known raw history key = some selected ∧
        compatibleTableFit ctx origin.primitive size known raw history key selected := by
  classical
  have bits := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (show 2^NativeGoldBlockCode.logSize ctx.parameters.code = 2^5 from size)
  obtain ⟨coeff, length, shape, covered, publicEq⟩ := certificate.fits_native_draw bits
  have fit : compatibleTableFit ctx origin.primitive size (recovered dummy ctx cut.decoded cut.source)
      (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) history key coeff :=
    ⟨history, List.Sublist.refl _, InputIndexedOracle.block w key 0 1024,
      (NativeFinalBackwardQuote.observed_quote_iff_compatible history key w _ truthful).mpr (fun _ _ => rfl), covered⟩
  have present := Exists.intro coeff fit
  have included : (Finset.univ.image (nativeDraw key w)).image (Fin.cast size.symm) ⊆
      fitting ctx origin.primitive (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) coeff := by
    intro p member
    obtain ⟨_, drawn, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp drawn
    exact covered i
  have count := Finset.card_le_card included
  rw [Finset.card_image_of_injective _ (Fin.cast_injective _)] at count
  exact ⟨coeff, length, shape, count, fit, publicEq, present.choose,
    by rw [compatibleTableSelection, dite_eq_left present], present.choose_spec⟩

/-- A shared snapshot preserves the public table witness and the pre-read selection at reconstruction. -/
theorem reconstruction_compatible_selection {A : Type} {program : Program A} {w : World} {dummy : Digest}
    {left ctx : Context} {early late : InputIndexedOracle.Input}
    (first : NativeFinalPairedAvailability.AtCut program dummy w left early)
    (cut : NativeFinalPairedAvailability.AtCut program dummy w ctx late)
    (a : CacheBackedSingleOpening.Origin left) (origin : CacheBackedSingleOpening.Origin ctx)
    (parameters : left.parameters = ctx.parameters) (root : left.root = ctx.root)
    (leftSize : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : left.parameters.queries.val = 128) (words : List NativeFieldRepresentation.GoldWord)
    (certificate : NativeFinalPublicReconstruction.PublicInputSubsetFit program w dummy early left first a leftSize quota words)
    (history : List Observation) (truthful : ObservationReplay.Agrees w history) :
    let known := recovered dummy ctx cut.decoded cut.source
    let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
    let back := ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val
    ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients ctx) (length : ctx.parameters.code.messageLength.val = 2^back)
      (shape : ctx.parameters.numVariables.val = ctx.parameters.leftVariables.val + back),
      (Finset.univ.image (nativeDraw early w)).card ≤ (fitting ctx origin.primitive known raw coeff).card ∧
      compatibleTableFit ctx origin.primitive size known raw history early coeff ∧
      (let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
       let table := RectangularMatrixResponse.extractTable domain origin.capacity (fun p row => BlockEncoder.encode domain (coeff row) p)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨ctx.parameters.numVariables.val, ctx.parameters.width.val, words⟩
          (FlatMatrixFold.index ctx.parameters.numVariables.val cell).val) ∧
      ∃ selected, compatibleTableSelection ctx origin.primitive size known raw history early = some selected ∧
        compatibleTableFit ctx origin.primitive size known raw history early selected := by
  have witness := public_input_compatible_selection certificate history truthful
  obtain ⟨context, rootAt, source⟩ := NativeFinalPairedAvailability.shared_snapshot first cut parameters root
  cases left
  cases ctx
  simp only at parameters
  cases parameters
  unfold recovered SingleOpeningConcreteColumnFamily.source at witness ⊢
  rw [← context, ← rootAt, ← source]
  exact witness

/-- Twenty-two certified public columns leave at most ten discrepancies in the reconstruction snapshot. -/
theorem certified_draw_confinement_lifetime {A M : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4) :
    law {w | ∃ (left right : Context) (early late : InputIndexedOracle.Input)
      (first : NativeFinalPairedAvailability.AtCut program dummy w left early)
      (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := M) program w right late)
      (a : CacheBackedSingleOpening.Origin left) (leftSize : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
      (leftQuota : left.parameters.queries.val = 128) (words : List NativeFieldRepresentation.GoldWord),
      left.parameters = right.parameters ∧ left.root = right.root ∧ right.parameters = allocated.parameters ∧
      NativeFinalPublicReconstruction.PublicInputSubsetFit program w dummy early left first a leftSize leftQuota words ∧
      4690 ≤ late.length ∧
      (22 ≤ (Finset.univ.image (nativeDraw early w)).card ∨
        (recovered dummy right second.decoded second.source).card ≤ (Finset.univ.image (nativeDraw early w)).card + 10) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right words} ≤
      ExpectedHazard.charge
        (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy NativeMerkleShapeFamily.shape)
        (CheckpointCollision.loss unifSpec NativeMerkleShapeFamily.shape)
        ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
        (CheckpointExecution.empty NativeMerkleShapeFamily.shape) +
      ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
       ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
        ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)) := by
  apply (measure_mono ?_).trans (public_fold_request_bytes_bound M program dummy allocated primitive size quota
    messages width 10 4690 _ ten_errors_byte_calibration)
  rintro w ⟨left, right, early, late, first, second, receipt, a, leftSize, leftQuota, words, parameters,
    root, fixed, cert, long, large, wrong⟩
  obtain ⟨coeff, length, shape, count, _, publicEq, _⟩ :=
    reconstruction_compatible_selection first second a receipt.origin parameters root leftSize receipt.size leftQuota
      words cert _ ((OracleProgram.prefix_replay second.read.position program).truthful w)
  obtain ⟨_, completion, _, executed, _, _⟩ := receipt.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin right receipt.choose receipt.fuel receipt.memory w
    receipt.work completion executed).prepared
  refine ⟨right, late, second, receipt, prepared, coeff, words, fixed, long, ?_, publicEq, wrong⟩
  have cap : (recovered dummy right second.decoded second.source).card ≤ 32 :=
    (Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans receipt.size)
  rcases large with h | h <;> omega


theorem key_switch_joint_checkpoint_bound_with_root (M L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) (rootBudget : ENNReal)
    (rootPaid : law {w | NativeRootFamilyLifetime.Bad dummy (run program w).run.2} ≤ rootBudget) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (_a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (right : Context) (late : InputIndexedOracle.Input) (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w right late),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧
      (∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ right.parameters = allocated.parameters ∧
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root ∧
      (∀ i : Fin 4, ¬ (NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w cut.read.position (18+i.val) ∧
        NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w second.read.position (21-i.val))) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values} ≤
      (((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (rootBudget +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law))) := by
  have erasure := NativeFinalPublicReconstruction.subset_erasure_or_receipt_lifetime (Memory := M) program dummy allocated origin size messages width
  have checkpoint := rootPaid
  have matrix := NativeFinalMatrixSeparation.lifetime program dummy allocated origin.primitive size messages width
  have confined := NativeFinalColumnWork.byte_lifetime_of_min_request_length program dummy allocated origin.primitive
    17 4690 size quota ((1 : ENNReal)/2^129) ten_errors_byte_calibration
  have sparse := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add erasure
    ((measure_union_le _ _).trans (add_le_add checkpoint ((measure_union_le _ _).trans
      (add_le_add matrix ((measure_union_le _ _).trans (add_le_add confined sparse))))))))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, exclude, wrong⟩
  have available : (recovered dummy right second.decoded second.source).card ≤ 32 :=
    (Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans b.size)
  have same : (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).parameters = right.parameters :=
    fixed.trans rightFixed.symm
  obtain ⟨_, completion, _, executed, _, _⟩ := b.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin right b.choose b.fuel b.memory w b.work completion executed).prepared
  let earlier := fun j => NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w cut.read.position j
  let later := fun j => NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w second.read.position j
  let fits := fun j => PublicFitAbove cut a.origin reached.product.front.table.values j
  generalize targetEq : (w ∈ (_ ∪ _ : Set World)) = charged
  have leftCase (j : ℕ) (absent : ¬ fits j) : charged ∨ earlier j := by
    rcases known_input_small_public_fit_cases program w ctx single batch memory reached result computed observed framed acc
        out pos receipt member dummy allocated origin key cut a fixed messages j absent with coverage | collision | bad | failed | erased | limited | few
    · left; rw [← targetEq]; exact Or.inl (Or.inr (Or.inl coverage))
    · left; rw [← targetEq]; exact Or.inl (Or.inr (Or.inr collision))
    · left; rw [← targetEq]; exact Or.inr (Or.inl bad)
    · left; rw [← targetEq]; exact Or.inr (Or.inr (Or.inl failed))
    · left; rw [← targetEq]; exact Or.inl (Or.inl erased)
    · exact Or.inr limited
    · left; rw [← targetEq]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cut.read.position, ?_⟩)))
      simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
        cut.read.selected, Option.elim_some] using few
  have rightCase (j : ℕ) (upper : j ≤ 31) (present : fits j) : charged ∨ later (38-j) := by
    obtain ⟨ref, _, _, large, publicEq⟩ := (public_fit_shared_snapshot cut second a.origin b.origin same root _ j).mp present
    rcases public_fold_confinement_at_read second b prepared ref reached.product.front.table.values (31-j)
        (rightFixed ▸ messages) (by dsimp only; omega) publicEq wrong with bad | failed | limited | few
    · left; rw [← targetEq]; exact Or.inr (Or.inl bad)
    · left; rw [← targetEq]
      exact Or.inr (Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program w dummy right allocated
        rightFixed b.origin.primitive origin.primitive).mp failed)))
    · right
      rw [show 38-j = 7+(31-j) by omega]
      exact (NativeFinalNoNearbyColumns.event_congr _ w dummy right allocated rightFixed b.origin.primitive origin.primitive _).mp limited
    · left; rw [← targetEq]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨second.read.position, ?_⟩)))
      simpa only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest,
        second.read.selected, Option.elim_some] using few
  by_contra unpaid
  have seed : fits 17 := by
    by_contra absent
    have hit := (leftCase 17 absent).resolve_left unpaid
    have long := original_known_input_request_bytes program w ctx single batch memory reached result computed receipt member
      key a ringSize lwe bits (by rw [fixed, width]) (fixed ▸ arity)
    apply unpaid
    rw [← targetEq]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cut.read.position, by simpa only [ScalarEquationWork.selectedBytes, cut.read.selected] using long, hit⟩)))
  have step (i : Fin 4) (prior : fits (17+i.val)) : fits (18+i.val) := by
    by_contra absent
    have bound := i.isLt
    have x := (leftCase _ absent).resolve_left unpaid
    have y := (rightCase _ (by omega) prior).resolve_left unpaid
    rw [show 38-(17+i.val) = 21-i.val by omega] at y
    exact exclude i ⟨x, y⟩
  have hit := (rightCase 21 (by decide) (step 3 (step 2 (step 1 (step 0 seed))))).resolve_left unpaid
  obtain ⟨binding, extension⟩ := reconstruction_binding_lineage ctx single batch memory w reached result computed
    framed acc out small opening
  have long := original_key_switch_receipt_bytes b prepared ctx.front.parent ctx.front.input reached.product.front.bound
    binding ringSize lwe bits extension (by rw [rightFixed, width]) (rightFixed ▸ arity)
  apply unpaid
  rw [← targetEq]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨second.read.position, by simpa only [ScalarEquationWork.selectedBytes, second.read.selected] using long, hit⟩)))

def CheckpointPairFailure {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (w : World) (left right : ℕ) : Prop :=
  ∃ i : Fin 4, NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w left (18+i.val) ∧
    NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w right (21-i.val)

theorem sharp_joint_checkpoint_pair_budget {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (cap : ℕ) (eligible : ℕ → ℕ → NativeIndexExposureRisk.Packet (Program A) A → Prop)
    (bounded : ∀ n w, (∑' offset, {other | eligible n offset (runPrefix (n+offset+1) program other).run}.indicator
      (fun _ => (1 : ENNReal)) w) ≤ cap) :
    law {w | ∃ (i : Fin 4) (n offset : ℕ), eligible n offset (runPrefix (n+offset+1) program w).run ∧
      4096 ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix n program w).run ∧
      NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w n (18+i.val) ∧
      NativeFinalNoNearbyColumns.FailureAt dummy ctx primitive program w (n+offset+1) (21-i.val)} ≤
      (∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) ∂law) * ((cap : ENNReal) * (3/2^195)) := by
  rw [Set.ofPred_exists]
  apply (measure_iUnion_le _).trans
  let exponent := fun i : Fin 4 => if i.val = 0 ∨ i.val = 3 then 196 else 195
  let work := ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) ∂law
  have measured : Measurable (fun w : World => (ScalarLogWork.bytes (run program w).run.2 : ENNReal)) :=
    OracleExecutionLaw.score_measurable (OracleProgram.run_replay program) (fun packet => (ScalarLogWork.bytes packet.2 : ENNReal))
  have each (i : Fin 4) := NativeFinalColumnWork.attacker_pair_product_bytes_with_request_floor program dummy ctx
    primitive size quota (18+i.val) (21-i.val) cap 4096 (by decide) eligible bounded
  have rate (i : Fin 4) : NativeFinalNoNearbyColumns.rate (18+i.val) *
      NativeFinalNoNearbyColumns.rate (21-i.val) / 4096 ≤ (1 : ENNReal)/2^(exponent i) := by
    have numeric : (((18+i.val : ℕ) : NNReal)/32)^128 * (((21-i.val : ℕ) : NNReal)/32)^128 / 4096 ≤ 1/2^(exponent i) := by
      rw [← NNReal.coe_le_coe]
      fin_cases i <;> norm_num [exponent]
    simpa only [NativeFinalNoNearbyColumns.rate, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one,
      ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_div (by positivity : (32 : NNReal) ≠ 0),
      ENNReal.coe_div (by positivity : (4096 : NNReal) ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^exponent i ≠ 0)] using ENNReal.coe_le_coe.mpr numeric
  have estimate (i : Fin 4) := (each i).trans (show _ ≤ work * ((cap : ENNReal) * (1/2^(exponent i))) from by
    rw [lintegral_mul_const _ measured]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (rate i)))
  apply (ENNReal.tsum_le_tsum estimate).trans_eq
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_fintype, Fin.sum_univ_four]
  change work * (↑cap * (1/2^196 + 1/2^195 + 1/2^195 + 1/2^196)) = _
  congr 2
  have numeric : (1 : NNReal)/2^196 + 1/2^195 + 1/2^195 + 1/2^196 = 3/2^195 := by
    rw [← NNReal.coe_inj]
    norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by positivity : (2 : NNReal)^196 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^195 ≠ 0)] using congrArg (fun x : NNReal => (x : ENNReal)) numeric

theorem sharp_ranked_key_switch_checkpoint_bound (M L R : Type) {A : Type} (program : Program A) (dummy : Digest)
    (allocated : Context) (origin : CacheBackedSingleOpening.Origin allocated)
    (size : 2^NativeGoldBlockCode.logSize allocated.parameters.code = 32) (quota : allocated.parameters.queries.val = 128)
    (messages : allocated.parameters.code.messageBlocks.val = 8) (width : allocated.parameters.width.val = 4)
    (arity : allocated.parameters.numVariables.val ≤ 21) (cap : ℕ)
    (eligible : ℕ → ℕ → NativeIndexExposureRisk.Packet (Program A) A → Prop)
    (rootBudget : ENNReal)
    (rootPaid : law {w | NativeRootFamilyLifetime.Bad dummy (run program w).run.2} ≤ rootBudget) :
    law {w | ∃ (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
      (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (result : NativeGoldKeySwitchExtraction.Outcome M) (receipt : NativeGoldRelationOpenings.Receipt M)
      (key : InputIndexedOracle.Input)
      (cut : NativeFinalPairedAvailability.AtCut program dummy w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (_a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := L) program w (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) key)
      (right : Context) (late : InputIndexedOracle.Input) (second : NativeFinalPairedAvailability.AtCut program dummy w right late)
      (_b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := R) program w right late),
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.1 = .verification reached result ∧
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) w).run.2.Sublist (run program w).run.2 ∧
      NativeTranscriptFraming.Framed ctx.front.parent ∧ ctx.front.input.accumulator.val.length ≤ 2048 ∧
      ctx.front.input.outputA.val.length ≤ 728 ∧ (ctx.front.input.parameters 3).width.val ≠ 0 ∧
      receipt ∈ reached.product.front.input.receipts ∧ receipt.call.source.parameters = allocated.parameters ∧
      ctx.front.input.key.config.n.val = 1024 ∧ ctx.front.input.key.config.lwe.val = 728 ∧
      ctx.front.input.key.config.bits.val = 5 ∧
      (∀ i, (ctx.front.input.parameters i).width.val ≤ 4 ∧ (ctx.front.input.parameters i).numVariables.val ≤ 21) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ right.parameters = allocated.parameters ∧
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root = right.root ∧
      (CheckpointPairFailure program dummy allocated origin.primitive w cut.read.position second.read.position →
       ∃ n offset, ((cut.read.position = n ∧ second.read.position = n+offset+1) ∨
        (second.read.position = n ∧ cut.read.position = n+offset+1)) ∧
        NativeFinalColumnWork.rankedContinuation program n cap (eligible n) offset (runPrefix (n+offset+1) program w).run) ∧
      ¬ NativeFinalPublicReconstruction.PublicFold right reached.product.front.table.values} ≤
      ((((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ w, ProgramReceiptCoverage.totalCharge program w ∂law) + ∫⁻ w, ProgramReceiptCollision.totalCharge program w ∂law) +
      (rootBudget +
       ((∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^227) ∂law) +
        ((∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * ((1 : ENNReal)/2^129) ∂law) +
         ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law)))) +
      (∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) ∂law) * ((cap : ENNReal) * (3/2^195)) := by
  classical
  have rest := key_switch_joint_checkpoint_bound_with_root M L R program dummy allocated origin size quota messages width arity rootBudget rootPaid
  have pairs := sharp_joint_checkpoint_pair_budget program dummy allocated origin.primitive size quota cap
    (fun n => NativeFinalColumnWork.rankedContinuation program n cap (eligible n))
    (fun n => NativeFinalColumnWork.rankedContinuation_budget program n cap (eligible n))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add rest pairs))
  rintro w ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
    computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
    rightFixed, root, rank, wrong⟩
  by_cases joint : ∃ i : Fin 4, NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w
      cut.read.position (18+i.val) ∧ NativeFinalNoNearbyColumns.FailureAt dummy allocated origin.primitive program w
        second.read.position (21-i.val)
  · right
    obtain ⟨n, offset, order, ranked⟩ := rank joint
    obtain ⟨i, x, y⟩ := joint
    rcases order with ⟨first, last⟩ | ⟨first, last⟩
    · have long := original_known_input_request_bytes program w ctx single batch memory reached result computed receipt member
        key a ringSize lwe bits (by rw [fixed, width]) (fixed ▸ arity)
      refine ⟨i, n, offset, ranked, ?_, first ▸ x, last ▸ y⟩
      rw [← first, ScalarEquationWork.selectedBytes, cut.read.selected]
      exact (by decide : 4096 ≤ 4690).trans long
    · let j : Fin 4 := ⟨3-i.val, by omega⟩
      have hi := i.isLt
      have aEq : 18+j.val = 21-i.val := by dsimp [j]; omega
      have bEq : 21-j.val = 18+i.val := by dsimp [j]; omega
      obtain ⟨_, completion, _, executed, _, _⟩ := b.accepted
      have prepared := (NativeGoldPcsProgram.completed_origin right b.choose b.fuel b.memory w b.work completion executed).prepared
      obtain ⟨binding, extension⟩ := reconstruction_binding_lineage ctx single batch memory w reached result computed framed acc out small opening
      have long := original_key_switch_receipt_bytes b prepared ctx.front.parent ctx.front.input reached.product.front.bound
        binding ringSize lwe bits extension (by rw [rightFixed, width]) (rightFixed ▸ arity)
      refine ⟨j, n, offset, ranked, ?_, by rw [aEq, ← first]; exact y, by rw [bEq, ← last]; exact x⟩
      rw [← first, ScalarEquationWork.selectedBytes, second.read.selected]
      exact (by decide : 4096 ≤ 4690).trans long
  · exact Or.inl ⟨ctx, single, batch, memory, reached, result, receipt, key, cut, a, right, late, second, b,
      computed, observed, framed, acc, out, pos, member, fixed, ringSize, lwe, bits, small, opening,
      rightFixed, root, fun i h => joint ⟨i,h⟩, wrong⟩


end
end FormalProof4FHE.HasteBoots.VerifierColumnInspection