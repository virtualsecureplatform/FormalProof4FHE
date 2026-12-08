module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
public import FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
open ConstructedGoldPbsExternalRetryRisk (Slow attempts)
open NativeFields (goldilocksModulus)
open NativeTranscript (Transcript Observation)
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeGoldPcsWire (Query)
open NativeLookupRequestWire (Row)
open NativeBrakedownParameters (Description Geometry)
open NativeBrakedownContext (Parameters RowDescription)
open NativePrefixCodec (Vector)
open OracleProgram (Program run)
noncomputable section

theorem safe_of_subset {first total : List Observation} {w : World}
    (safe : ¬Slow total w) (sub : first ⊆ total) : ¬Slow first w := by
  rintro ⟨k,n,read,short⟩
  obtain ⟨o,mem,hit⟩ := List.any_eq_true.mp read
  exact safe ⟨k,n,List.any_eq_true.mpr ⟨o,sub mem,hit⟩,short⟩

/-- A field phase pays its own reads even when its first candidate is
the first positive exposure of that key in the entire service. -/
theorem field_count (parent : Transcript) (label : Input) (n fuel : ℕ) (w : World) :
    let log := (run (NativeFieldVector.request goldilocksModulus fuel parent label n) w).run.2
    ¬Slow log w → log.length ≤ attempts n+3 := by
  intro log safe
  let phase := (NativeTranscript.beginField parent label goldilocksModulus n).run.1
  let s := NativeFieldVector.initial phase n
  have cost := (ConstructedGoldPbsExternalSamplingCost.field_cost goldilocksModulus fuel parent label n w).1
  change log.length = 1+(NativeFieldVector.execute goldilocksModulus fuel s w).2.length+_ at cost
  by_cases zero : fuel = 0 ∨ n = 0
  · have noDraw : (NativeFieldVector.execute goldilocksModulus fuel s w).2.length = 0 := by
      rcases zero with h | h
      · subst fuel; rfl
      · apply congrArg List.length (congrArg Prod.snd (NativeFieldVector.execute_complete _ _ _ _ h))
    rw [noDraw] at cost
    split at cost <;> omega
  · obtain ⟨steps,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => zero (Or.inl h))
    have positive : s.remaining ≠ 0 := fun h => zero (Or.inr h)
    let raw := InputIndexedOracle.bytes w phase.pending.input phase.consumed.length (CanonicalByteSampler.byteCount goldilocksModulus)
    have first : Observation.output phase.pending.input phase.consumed.length raw ∈ log := by
      simp only [log,NativeFieldVector.run_request,NativeFieldVector.driveExecute,List.mem_append]
      right; left
      change _ ∈ (NativeFieldVector.execute goldilocksModulus (steps+1) s w).2
      simp only [NativeFieldVector.execute,positive,ite_false,NativeFieldObservationScope.trial_log,List.singleton_append]
      exact List.mem_cons_self
    have seen : CausalStreamExposure.seen log phase.pending.input = true := by
      apply List.any_eq_true.mpr
      refine ⟨_,first,?_⟩
      simp only [CausalStreamExposure.touches,decide_eq_true_eq,true_and,raw,InputIndexedOracle.bytes_length]
      decide +kernel
    exact (ConstructedGoldPbsExternalRetryRisk.field_budget safe parent label n _ seen).1

private theorem single_binding_count {C : Type} (row : RowDescription C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Query) (values : Row) (w : World) :
    (run (NativeGoldPcsBinding.protocol row p parent root q values) w).run.2.length ≤ 1 := by
  by_cases valid : NativeGoldPcsBinding.check p q values = true
  · cases ser : NativeBrakedownContext.input row p with
    | none => rw [NativeGoldPcsBinding.serialization_failure row p parent root q values w valid (by simp [ser])]; decide
    | some data => rw [NativeGoldPcsBinding.accepted row p parent root q values w valid data ser]; exact Nat.le_refl 1
  · rw [NativeGoldPcsBinding.rejected row p parent root q values w valid]; decide

private theorem batch_binding_count {C : Type} (row : RowDescription C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Vector Query) (values : Vector Row) (w : World) :
    (run (NativeGoldBatchBinding.protocol row p parent root q values) w).run.2.length ≤ 1 := by
  by_cases valid : NativeGoldBatchBinding.check p q values = true
  · cases ser : NativeBrakedownContext.input row p with
    | none => rw [NativeGoldBatchBinding.serialization_failure row p parent root q values w valid (by simp [ser])]; decide
    | some data => rw [NativeGoldBatchBinding.accepted row p parent root q values w valid data ser]; exact Nat.le_refl 1
  · rw [NativeGoldBatchBinding.rejected row p parent root q values w valid]; decide

private theorem attempts_mono : Monotone attempts := by
  intro x y le
  dsimp [attempts]
  omega

private theorem row_floor (row : Row) : row.val.length ≤ (NativeLookupRequestWire.rowCodec.encode row).length := by
  have count (xs : List NativeUsizeMessage.Usize) : xs.length ≤ (xs.flatMap NativeUsizeMessage.encode).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have pos : 0 < (NativeUsizeMessage.encode x).length := by
        unfold NativeUsizeMessage.encode
        split <;> (try split) <;> (try split) <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  change _ ≤ (_ ++ row.val.flatMap NativeUsizeMessage.encode).length
  rw [List.length_append]
  exact (count _).trans (Nat.le_add_left _ _)

/-- A checked opening contains at least one full column. Its encoded bytes
pay for the geometric random matrix even if all later column checks fail. -/
theorem random_count_le_columns {C : Type} (d : Description C) (p : Parameters C) (g : Geometry)
    (built : NativeBrakedownParameters.build d p = some g)
    (columns : Vector NativeGoldColumnAuthentication.Column) (nonempty : columns.val ≠ [])
    (shape : ∀ c ∈ columns.val, c.values.val.length = g.columnWords) :
    g.randomCount.val ≤ p.width.val * ((NativePrefixCodec.vector NativeGoldColumnAuthentication.columnCodec).encode columns).length := by
  obtain ⟨_,_,block,_,_,words,_,_,count⟩ := NativeBrakedownParameters.computed_sizes d p g built
  have positive := (NativeBrakedownParameters.build_spec d p g built).code.2.2.2.2
  have rows : g.rows ≤ g.columnWords := by
    rw [words]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [count,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  obtain ⟨c,rest,h⟩ := List.exists_cons_of_ne_nil nonempty
  have first := row_floor c.values
  rw [shape c (by simp [h])] at first
  change g.rows ≤ (_ ++ columns.val.flatMap NativeGoldColumnAuthentication.columnCodec.encode).length
  rw [List.length_append]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  rw [h,List.flatMap_cons,List.length_append,NativeGoldColumnAuthentication.column_encode,List.length_append]
  omega

private theorem single_prelude_count {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Query) (v : Row) (o : NativeGoldPcsOpening.Opening) (fuel : ℕ) (w : World) :
    let log := (run (NativeGoldPcsPrelude.protocol d p parent root q v o fuel) w).run.2
    ¬Slow log w → log.length ≤ attempts (p.width.val*(NativeGoldPcsOpening.codec.encode o).length)+4 := by
  simp only [NativeGoldPcsPrelude.run_protocol]
  cases built : NativeBrakedownParameters.build d p with
  | none => intro _; exact Nat.zero_le _
  | some g =>
    by_cases ok : NativeGoldPcsOpening.check g p.queries o = true
    · simp only [ite_eq_left ok]
      have bindCost := single_binding_count d.row p parent root q v w
      cases bound : (run (NativeGoldPcsBinding.protocol d.row p parent root q v) w).run.1 with
      | none => intro _; exact bindCost.trans (by omega)
      | some t =>
        intro safe
        have small := (NativeGoldPcsOpening.check_iff ..).mp ok
        have count := random_count_le_columns d p g built o.columns small.nonempty (fun c mem => (small.columns c mem).1)
        have allBytes : g.randomCount.val ≤ p.width.val*(NativeGoldPcsOpening.codec.encode o).length := by
          apply count.trans (Nat.mul_le_mul_left _ _)
          rw [NativeGoldPcsOpening.encode,List.length_append,List.length_append]
          omega
        have boundField := field_count (NativePrimeRequest.prepare t .vector) NativeGoldPcsPrelude.randomLabel g.randomCount.val fuel w
          (safe_of_subset safe (List.subset_append_right ..))
        change (run (NativeGoldPcsPrelude.sample g fuel t) w).run.2.length ≤ _ at boundField
        have growth := attempts_mono allBytes
        rw [List.length_append]
        omega
    · simp only [ite_eq_right ok]; intro _; exact Nat.zero_le _

private theorem batch_prelude_count {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Vector Query) (v : Vector Row) (o : NativeGoldBatchOpening.Opening) (fuel : ℕ) (w : World) :
    let log := (run (NativeGoldBatchPrelude.protocol d p parent root q v o fuel) w).run.2
    ¬Slow log w → log.length ≤ attempts (p.width.val*(NativeGoldBatchOpening.codec.encode o).length)+4 := by
  simp only [NativeGoldBatchPrelude.run_protocol]
  cases built : NativeBrakedownParameters.build d p with
  | none => intro _; exact Nat.zero_le _
  | some g =>
    have bindCost := batch_binding_count d.row p parent root q v w
    cases bound : (run (NativeGoldBatchBinding.protocol d.row p parent root q v) w).run.1 with
    | none => intro _; exact bindCost.trans (by omega)
    | some t =>
      dsimp only
      split
      next ok =>
        intro safe
        have small := (NativeGoldBatchOpening.check_iff ..).mp ok
        have count := random_count_le_columns d p g built o.columns small.nonempty (fun c mem => (small.columns c mem).1)
        have allBytes : g.randomCount.val ≤ p.width.val*(NativeGoldBatchOpening.codec.encode o).length := by
          apply count.trans (Nat.mul_le_mul_left _ _)
          rw [NativeGoldBatchOpening.encode,List.length_append,List.length_append]
          omega
        have boundField := field_count (NativePrimeRequest.prepare t.parent .vector) NativeGoldBatchPrelude.randomLabel g.randomCount.val fuel w
          (safe_of_subset safe (List.subset_append_right ..))
        change (run (NativeGoldBatchPrelude.sample g fuel t.parent) w).run.2.length ≤ _ at boundField
        have growth := attempts_mono allBytes
        rw [List.length_append]
        omega
      next => intro _; exact bindCost.trans (by omega)

private theorem single_column_count {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Query) (v : Row) (o : NativeGoldPcsOpening.Opening) (fuel : ℕ) (w : World) :
    let log := (run (NativeGoldPcsColumns.protocol d p parent root q v o fuel) w).run.2
    ¬Slow log w → log.length ≤ attempts (p.width.val*(NativeGoldPcsOpening.codec.encode o).length)+6 := by
  simp only [NativeGoldPcsColumns.run_protocol]
  intro safe
  have before := single_prelude_count d p parent root q v o fuel w (safe_of_subset safe (List.subset_append_left ..))
  have later (prior : NativeGoldPcsPrelude.Outcome) :
      (run (NativeGoldPcsColumns.continuePrelude d p q o prior) w).run.2.length ≤ 2 := by
    cases prior with
    | rejected => exact Nat.zero_le _
    | sampling g status =>
      cases status with
      | suspended => exact Nat.zero_le _
      | finished state next =>
        change (run (NativeGoldPcsColumns.afterField d p q o g (.finished state next)) w).run.2.length ≤ 2
        rw [NativeGoldPcsColumns.run_afterField]
        cases NativeGoldPcsArithmetic.structured p.width.val p.leftVariables.val q.models with
        | none => exact Nat.zero_le _
        | some weights =>
          let request := NativeIndexRequest.request (NativeGoldPcsWire.bindResponses next o.test o.evaluation) NativeGoldPcsColumns.label (d.row.blocks p.code) p.queries
          have reads := (ConstructedGoldPbsExternalSamplingCost.index_cost (NativeGoldPcsWire.bindResponses next o.test o.evaluation) NativeGoldPcsColumns.label
            (d.row.blocks p.code) p.queries w).1
          have cap : (run request w).run.2.length ≤ 2 := by rw [reads]; split <;> decide
          dsimp only
          split <;> exact cap
  rw [List.length_append]
  exact (Nat.add_le_add before (later _)).trans (by omega)

private theorem batch_column_count {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Vector Query) (v : Vector Row) (o : NativeGoldBatchOpening.Opening) (fuel : ℕ) (w : World) :
    let log := (run (NativeGoldBatchColumns.protocol d p parent root q v o fuel) w).run.2
    ¬Slow log w → log.length ≤ attempts (p.width.val*(NativeGoldBatchOpening.codec.encode o).length)+6 := by
  simp only [NativeGoldBatchColumns.run_protocol]
  intro safe
  have before := batch_prelude_count d p parent root q v o fuel w (safe_of_subset safe (List.subset_append_left ..))
  have later (prior : NativeGoldBatchPrelude.Outcome) :
      (run (NativeGoldBatchColumns.continuePrelude d p o prior) w).run.2.length ≤ 2 := by
    cases prior with
    | rejected => exact Nat.zero_le _
    | sampling g binding status =>
      cases status with
      | suspended => exact Nat.zero_le _
      | finished state next =>
        change (run (NativeGoldBatchColumns.afterField d p o g binding (.finished state next)) w).run.2.length ≤ 2
        rw [NativeGoldBatchColumns.run_afterField]
        cases NativeGoldBatchColumns.structured p binding.queries with
        | none => exact Nat.zero_le _
        | some weights =>
          let request := NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next o) NativeGoldBatchColumns.label (d.row.blocks p.code) p.queries
          have reads := (ConstructedGoldPbsExternalSamplingCost.index_cost (NativeGoldBatchOpening.bindResponses next o) NativeGoldBatchColumns.label
            (d.row.blocks p.code) p.queries w).1
          have cap : (run request w).run.2.length ≤ 2 := by rw [reads]; split <;> decide
          dsimp only
          split <;> exact cap
  rw [List.length_append]
  exact (Nat.add_le_add before (later _)).trans (by omega)

private theorem paid_count {log : List Observation} {bytes : ℕ}
    (paid : CausalHashWorkerPool.logCost NativeGoldColumnWorkerCost.charge log ≤ 3*bytes) :
    log.length ≤ (3*bytes)/64 := by
  have h := (NativeGoldColumnWorkerCost.charge_bounds log).1.trans paid
  omega

/-- All observations of a single opening, including the binding hash, field
and index challenges, and any partial run of its Merkle workers. -/
theorem single_opening_count {M : Type} (ctx : NativeGoldPcsExecution.Context) (choose : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (fuel : ℕ) (mem : M) (w : World) :
    let bytes := (NativeGoldPcsOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → log.length ≤ attempts (ctx.parameters.width.val*bytes)+6+(3*bytes)/64 := by
  intro bytes log safe
  have pre : (run ctx.prefix w).run.2 ⊆ log := by
    simp only [log,NativeGoldPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.subset_append_left ..
  have prefixCount : (run ctx.prefix w).run.2.length ≤ attempts (ctx.parameters.width.val*bytes)+6 := by
    have h := safe_of_subset safe pre
    simp only [NativeGoldPcsExecution.Context.prefix,NativeGoldPcsWorkers.run_protocol,NativeGoldPcsEncoding.run_protocol] at h ⊢
    exact single_column_count NativeGoldBlockCode.description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel w h
  simp only [log,NativeGoldPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases prepared : (run ctx.prefix w).run.1 with
  | prepared work =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.length_append]
    exact Nat.add_le_add prefixCount (paid_count (NativeGoldColumnWorkerCost.single_opening_budget w ctx work prepared choose quiet fuel mem))
  | _ =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact prefixCount.trans (Nat.le_add_right _ _)

/-- All observations of a batch opening, including the binding hash, field
and index challenges, and any partial run of its Merkle workers. -/
theorem batch_opening_count {M : Type} (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (fuel : ℕ) (mem : M) (w : World) :
    let bytes := (NativeGoldBatchOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → log.length ≤ attempts (ctx.parameters.width.val*bytes)+6+(3*bytes)/64 := by
  intro bytes log safe
  have pre : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.2 ⊆ log := by
    simp only [log,NativeGoldBatchPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.subset_append_left ..
  have prefixCount : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.2.length ≤ attempts (ctx.parameters.width.val*bytes)+6 := by
    have h := safe_of_subset safe pre
    simp only [NativeGoldBatchPcsProgram.run_prepareProgram] at h ⊢
    exact batch_column_count NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel w h
  simp only [log,NativeGoldBatchPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.1 with
  | prepared work =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.length_append]
    exact Nat.add_le_add prefixCount (paid_count (NativeGoldColumnWorkerCost.batch_opening_budget w ctx work prepared choose quiet fuel mem))
  | _ =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact prefixCount.trans (Nat.le_add_right _ _)

private theorem width_four_price (n width bytes : ℕ) (small : width ≤ 4)
    (bounded : n ≤ attempts (width*bytes)+6+(3*bytes)/64) : n ≤ 5*bytes+14 := by
  have size := attempts_mono (Nat.mul_le_mul_right bytes small)
  dsimp [attempts] at size bounded
  omega

/-- The relation loop pays each reached opening from its own serialized
fields, including the last attempted opening on an early rejection. -/
theorem relation_opening_count {M : Type} (tables : NativeGoldBlockCode.Tables) (query : Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (workerFuel index : ℕ) (items : List NativeGoldRelationOpenings.Item) (before : NativeGoldRelationOpenings.Progress M)
    (w : World) (width : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4) :
    let bytes := (items.map (fun item => (NativeGoldPcsOpening.codec.encode item.2).length)).sum
    let log := (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.2
    ¬Slow log w → log.length ≤ 5*bytes+14*items.length := by
  dsimp only
  have trace := NativeGoldRelationOpenings.loop_trace tables query fieldFuel choose workerFuel index items before w
  generalize (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.1 = result,
    (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.2 = log at trace ⊢
  have entry (ix : ℕ) (item : NativeGoldRelationOpenings.Item) (old : NativeGoldRelationOpenings.Progress M)
      (out : NativeGoldPcsProgram.Outcome M) (ls : List Observation)
      (done : (run (NativeGoldPcsProgram.program ((⟨ix,item.1.1,query,item.1.2,item.2⟩ : NativeGoldRelationOpenings.Call).context
        tables fieldFuel old.parent) choose workerFuel old.memory) w).run = (out,ls))
      (size : item.1.1.parameters.width.val ≤ 4) (safe : ¬Slow ls w) :
      ls.length ≤ 5*(NativeGoldPcsOpening.codec.encode item.2).length+14 := by
    have paid := single_opening_count ((⟨ix,item.1.1,query,item.1.2,item.2⟩ : NativeGoldRelationOpenings.Call).context
      tables fieldFuel old.parent) choose quiet workerFuel old.memory w
    dsimp only at paid
    rw [done] at paid
    exact width_four_price _ _ _ size (paid safe)
  induction trace with
  | done => simp
  | stopped ix item rest old out ls done failed =>
    intro safe
    have head := entry ix item old out ls done (width item List.mem_cons_self) safe
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
  | passed ix item rest old after out ls result tail done advanced next ih =>
    intro safe
    have head := entry ix item old out ls done (width item List.mem_cons_self) (safe_of_subset safe (List.subset_append_left ..))
    have restCount := ih (fun i mem => width i (List.mem_cons_of_mem _ mem)) (safe_of_subset safe (List.subset_append_right ..))
    simp only [List.length_append,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem zipped_bytes (sources : List (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored × Row))
    (openings : List NativeGoldPcsOpening.Opening) :
    ((sources.zip openings).map (fun item => (NativeGoldPcsOpening.codec.encode item.2).length)).sum ≤
      (openings.flatMap NativeGoldPcsOpening.codec.encode).length := by
  induction sources generalizing openings with
  | nil => exact Nat.zero_le _
  | cons source sources ih =>
    cases openings with
    | nil => rfl
    | cons o rest => exact (Nat.add_le_add_left (ih rest) _).trans_eq (List.length_append ..).symm

/-- Counts the actual post-zerocheck relation continuation. The sum charges
each supplied opening once, including when a prior branch rejects. -/
theorem after_zero_count {M : Type} (ctx : NativeGoldRelationVerification.Context)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (mem : M) (w : World) (width : ∀ src ∈ ctx.sources.val, src.parameters.width.val ≤ 4) :
    let log := (run (NativeGoldRelationVerification.afterZero ctx prepared machine choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*((NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode ctx.proof.openings).length+
      14*ctx.sources.val.length := by
  have small : ∀ item ∈ NativeGoldRelationVerification.items ctx, item.1.1.parameters.width.val ≤ 4 := by
    intro item hit
    exact width _ (List.of_mem_zip (List.of_mem_zip hit).1).1
  have n : (NativeGoldRelationVerification.items ctx).length ≤ ctx.sources.val.length := by
    simp only [NativeGoldRelationVerification.items,List.length_zip]
    omega
  have size := zipped_bytes (ctx.sources.val.zip ctx.proof.values.val) ctx.proof.openings.val
  dsimp only
  unfold NativeGoldRelationVerification.afterZero
  split <;> try exact fun _ => Nat.zero_le _
  rename_i claim h
  cases NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values with
  | none => exact fun _ => Nat.zero_le _
  | some parent =>
    cases NativeGoldPcsWire.fromPairs claim.query with
    | none => exact fun _ => Nat.zero_le _
    | some query =>
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      intro safe
      have paid := relation_opening_count ctx.tables query ctx.fieldFuel choose quiet ctx.workerFuel 0 _ ⟨parent,mem,[]⟩ w small safe
      apply paid.trans (Nat.add_le_add (Nat.mul_le_mul_left 5 _) (Nat.mul_le_mul_left 14 n))
      change _ ≤ (_ ++ ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length
      rw [List.length_append]
      exact size.trans (Nat.le_add_left _ _)

/-- In the first calibrated Hadamard relation all 33 opening calls together
are charged to the canonical external request. -/
theorem hadamard_after_zero_count {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (roots : Vector Digest)
    (runtime : NativeGoldPbsHadamardContext.Runtime) (built : NativeGoldPbsHadamardContext.Built)
    (formed : NativeGoldPbsHadamardContext.construct (ConstructedGoldPbsHadamardContext.input bundle 8 1
      p.proof.payload.sources.evaluations roots) runtime = some built)
    (attached : runtime.proof = p.proof.payload.hadamard)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ q ws m w, (run (choose q ws m) w).run.2 = [])
    (mem : M) (w : World) :
    let log := (run (NativeGoldRelationVerification.afterZero built.context prepared machine choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*(ConstructedGoldPbsExternalPacketCodec.requestCodec.encode p).length+462 := by
  intro log safe
  have retained := ConstructedGoldPbsHadamardContext.retained_sources _ _ _ _ _ _ _ formed
  have bounds := after_zero_count built.context prepared machine choose quiet mem w (fun src hit => by
    rw [retained src hit]; exact ClassicalGoldParameterBounds.entry_width bundle 0) safe
  have sourceCount := (ConstructedGoldPbsExternalHadamardCost.fixed_shape _ _ _ _ _ _ formed).1
  have proof := (NativeGoldPbsHadamardContext.construct_spec _ _ _ formed).2.2.2.2.2.2.1
  rw [sourceCount,proof,attached] at bounds
  apply bounds.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 _) 462)
  simp only [ConstructedGoldPbsExternalPacketCodec.requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,
    ConstructedGoldPbsExternalPacketCodec.headerCodec,ConstructedGoldPbsExternalPacketCodec.relationCodec,
    NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,List.length_append]
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
