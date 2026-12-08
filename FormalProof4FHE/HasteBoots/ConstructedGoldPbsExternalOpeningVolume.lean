module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
open NativeFields (goldilocksModulus)
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open NativeGoldPcsWire (Query)
open NativeLookupRequestWire (Row)
open NativeRootMessage (Digest)
open NativeBrakedownParameters (Description Geometry)
open NativeBrakedownContext (Parameters RowDescription)
open NativePrefixCodec (Vector)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow attempts)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open OracleProgram (run)
noncomputable section

private theorem work_append (l r : List Observation) :
    observationWork (l++r) = observationWork l + observationWork r := by
  simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]
  omega

theorem prime_key_size (t : Transcript) (label : Input) (n : Usize) :
    (NativePrimeRequest.phase goldilocksModulus t .vector label n).pending.input.length =
      t.input.length+131+label.length := by
  simp only [NativePrimeRequest.phase,NativeTranscript.beginField,NativePrimeRequest.prepare,TypedFieldRequest.prepare,
    TypedFieldRequest.kindBytes,NativeTranscript.appendBytes,NativeTranscript.absorb,WriterT.run_mk,
    List.length_append,TranscriptFrame.encode_length,TranscriptFrame.littleEndian_length,Nat.add_assoc]
  have : (NativeTranscript.utf8 "typed request kind").length = 18 := by decide +kernel
  have : (NativeTranscript.utf8 "vector").length = 6 := by decide +kernel
  have : (NativeTranscript.utf8 "field challenge kind").length = 20 := by decide +kernel
  have : (NativeTranscript.utf8 "prime vector").length = 12 := by decide +kernel
  omega

/-- The next transcript contains a fixed-size receipt even when the reader
consumed rejected words. The raw rejected words are charged on the receipt query. -/
theorem prime_finished_size (t : Transcript) (label : Input) (n : Usize) (fuel : ℕ) (w : World)
    (s : NativeFieldVector.State) (next : Transcript)
    (done : (run (NativePrimeRequest.request goldilocksModulus fuel t .vector label n) w).run.1 = .finished s next) :
    next.input.length = t.input.length+228+2*label.length := by
  obtain ⟨raw,exec,finish,_⟩ := NativeFieldReceipt.finished_origin goldilocksModulus fuel n.val
    (NativePrimeRequest.prepare t .vector) label w s next done
  have header := NativeFieldVector.header_preserved goldilocksModulus fuel
    (NativeFieldVector.initial (NativePrimeRequest.phase goldilocksModulus t .vector label n) n.val) w
  rw [show (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial (NativePrimeRequest.phase goldilocksModulus t .vector label n) n.val) w).1 = s
    from congrArg Prod.fst exec] at header
  change s.phase.pending = (NativePrimeRequest.phase goldilocksModulus t .vector label n).pending ∧ s.phase.label = label at header
  rw [finish]
  change (s.phase.pending.input ++ TranscriptFrame.encode ⟨5,s.phase.label,(NativeTranscript.receipt w s.phase.consumed).run.1⟩).length = _
  rw [List.length_append,TranscriptFrame.encode_length,NativeTranscript.receipt_length,header.1,header.2,prime_key_size]
  change t.input.length+131+label.length+(17+label.length+80) = _
  omega

private theorem index_size (next : Transcript) (responseLabel msg columnLabel : Input) (domain count : Usize) :
    (NativeTranscript.requestInput (NativeIndexRequest.prepare (NativeTranscript.appendBytes next responseLabel msg) domain)
      columnLabel (count.val*8)).length = next.input.length + msg.length + responseLabel.length + columnLabel.length + 79 := by
  simp only [NativeIndexRequest.prepare,NativeTranscript.appendBytes,NativeTranscript.requestInput,NativeTranscript.absorb,
    List.length_append,TranscriptFrame.encode_length,TranscriptFrame.littleEndian_length]
  have : (NativeTranscript.utf8 "index domain").length = 12 := by decide +kernel
  omega

/-- Cost of the actual typed field sampler, using only its input transcript
and requested dimension. This includes suspension at any amount of fuel. -/
theorem prime_volume (t : Transcript) (label : Input) (n : Usize) (fuel : ℕ) (w : World) :
    let log := (run (NativePrimeRequest.request goldilocksModulus fuel t .vector label n) w).run.2
    ¬Slow log w → observationWork log ≤
      (attempts n+3)*(t.input.length+132+label.length)+2*(35+8*(attempts n+2)) := by
  intro log safe
  have count := ConstructedGoldPbsExternalOpeningCost.field_count (NativePrimeRequest.prepare t .vector) label n.val fuel w safe
  have cost := ConstructedGoldPbsExternalSamplingCost.field_cost goldilocksModulus fuel (NativePrimeRequest.prepare t .vector) label n.val w
  let s := NativeFieldVector.initial (NativePrimeRequest.phase goldilocksModulus t .vector label n) n.val
  let out := NativeFieldVector.execute goldilocksModulus fuel s w
  change log.length ≤ attempts n+3 at count
  change log.length = 1+out.2.length+(if out.1.remaining = 0 then 2 else 0) ∧ observationWork log =
    (1+out.2.length)*(1+(NativePrimeRequest.phase goldilocksModulus t .vector label n).pending.input.length)+
    (if out.1.remaining = 0 then 2*(1+((NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length+
      out.2.length*CanonicalByteSampler.byteCount goldilocksModulus)) else 0) at cost
  rw [prime_key_size,show (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length = 34 from by decide +kernel,
    show CanonicalByteSampler.byteCount goldilocksModulus = 8 from by decide +kernel,
    show 1+(t.input.length+131+label.length) = t.input.length+132+label.length from by omega] at cost
  have draws : 1+out.2.length ≤ attempts n+3 := by omega
  have paid := Nat.mul_le_mul_right (t.input.length+132+label.length) draws
  by_cases done : out.1.remaining = 0 <;> simp only [done,ite_true,ite_false] at cost <;> omega

/-- Oracle volume after binding the opening claim. The field reader reuses
the claim transcript. The two atomic column observations also include the
submitted responses, which together fit in the opening bytes. -/
def challengeVolume (parentBytes openingBytes requested : ℕ) : ℕ :=
  (attempts requested+3)*(parentBytes+160)+2*(35+8*(attempts requested+2))+
    2*(parentBytes+openingBytes+420)

theorem single_challenge_volume {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (q : Query) (o : NativeGoldPcsOpening.Opening) (g : Geometry) (fuel : ℕ) (w : World) :
    let field := (run (NativeGoldPcsPrelude.sample g fuel parent) w).run
    let tail := (run (NativeGoldPcsColumns.afterField d p q o g field.1) w).run.2
    ¬Slow (field.2++tail) w → observationWork (field.2++tail) ≤
      challengeVolume parent.input.length (NativeGoldPcsOpening.codec.encode o).length g.randomCount.val := by
  intro field tail safe
  have fieldPaid := prime_volume parent NativeGoldPcsPrelude.randomLabel g.randomCount fuel w
    (safe_of_subset safe (List.subset_append_left ..))
  have fieldLabel : NativeGoldPcsPrelude.randomLabel.length ≤ 28 := by decide +kernel
  have fieldPrice := Nat.mul_le_mul_left (attempts g.randomCount+3) (show
    parent.input.length+132+NativeGoldPcsPrelude.randomLabel.length ≤ parent.input.length+160 from by omega)
  have tailPaid : observationWork tail ≤ 2*(parent.input.length+(NativeGoldPcsOpening.codec.encode o).length+420) := by
    dsimp only [tail]
    cases outcome : field.1 with
    | suspended s => exact Nat.zero_le _
    | finished s next =>
      have finished := prime_finished_size parent NativeGoldPcsPrelude.randomLabel g.randomCount fuel w s next outcome
      rw [NativeGoldPcsColumns.run_afterField]
      cases NativeGoldPcsArithmetic.structured p.width.val p.leftVariables.val q.models with
      | none => exact Nat.zero_le _
      | some weight =>
        let msg := NativeGoldPcsWire.responses o.test o.evaluation
        have msgBytes : msg.length ≤ (NativeGoldPcsOpening.codec.encode o).length := by
          simp only [msg,NativeGoldPcsWire.responses_encode,NativeGoldPcsOpening.encode,List.length_append]
          omega
        let bound := NativeGoldPcsWire.bindResponses next o.test o.evaluation
        let key := NativeTranscript.requestInput (NativeIndexRequest.prepare bound (d.row.blocks p.code))
          NativeGoldPcsColumns.label (p.queries.val*8)
        have keySize : key.length = next.input.length+msg.length+(NativeTranscript.utf8 "mw linear responses").length+
            NativeGoldPcsColumns.label.length+79 := index_size next _ msg _ _ _
        have labels : (NativeTranscript.utf8 "mw linear responses").length+NativeGoldPcsColumns.label.length ≤ 52 := by decide +kernel
        have cost := (ConstructedGoldPbsExternalSamplingCost.index_cost bound NativeGoldPcsColumns.label
          (d.row.blocks p.code) p.queries w).2
        change observationWork _ = (if _ then 2*(1+key.length) else 0) at cost
        have limit : 1+key.length ≤ parent.input.length+(NativeGoldPcsOpening.codec.encode o).length+420 := by omega
        have cap : observationWork _ ≤ 2*(parent.input.length+(NativeGoldPcsOpening.codec.encode o).length+420) :=
          cost.le.trans (by split; exact Nat.mul_le_mul_left 2 limit; exact Nat.zero_le _)
        dsimp only
        split <;> exact cap
  rw [work_append]
  exact Nat.add_le_add (fieldPaid.trans (Nat.add_le_add_right fieldPrice _)) tailPaid

theorem batch_challenge_volume {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (b : NativeGoldBatchBinding.Bound) (o : NativeGoldBatchOpening.Opening) (g : Geometry) (fuel : ℕ) (w : World) :
    let field := (run (NativeGoldBatchPrelude.sample g fuel parent) w).run
    let tail := (run (NativeGoldBatchColumns.afterField d p o g b field.1) w).run.2
    ¬Slow (field.2++tail) w → observationWork (field.2++tail) ≤
      challengeVolume parent.input.length (NativeGoldBatchOpening.codec.encode o).length g.randomCount.val := by
  intro field tail safe
  have fieldPaid := prime_volume parent NativeGoldBatchPrelude.randomLabel g.randomCount fuel w
    (safe_of_subset safe (List.subset_append_left ..))
  have fieldLabel : NativeGoldBatchPrelude.randomLabel.length ≤ 28 := by decide +kernel
  have fieldPrice := Nat.mul_le_mul_left (attempts g.randomCount+3) (show
    parent.input.length+132+NativeGoldBatchPrelude.randomLabel.length ≤ parent.input.length+160 from by omega)
  have tailPaid : observationWork tail ≤ 2*(parent.input.length+(NativeGoldBatchOpening.codec.encode o).length+420) := by
    dsimp only [tail]
    cases outcome : field.1 with
    | suspended s => exact Nat.zero_le _
    | finished s next =>
      have finished := prime_finished_size parent NativeGoldBatchPrelude.randomLabel g.randomCount fuel w s next outcome
      rw [NativeGoldBatchColumns.run_afterField]
      cases NativeGoldBatchColumns.structured p b.queries with
      | none => exact Nat.zero_le _
      | some weight =>
        let msg := NativeLookupRequestWire.rowCodec.encode o.test ++ (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode o.evaluations
        have msgBytes : msg.length ≤ (NativeGoldBatchOpening.codec.encode o).length := by
          simp only [msg,NativeGoldBatchOpening.encode,List.length_append]
          omega
        let bound := NativeGoldBatchOpening.bindResponses next o
        let key := NativeTranscript.requestInput (NativeIndexRequest.prepare bound (d.row.blocks p.code))
          NativeGoldBatchColumns.label (p.queries.val*8)
        have keySize : key.length = next.input.length+msg.length+(NativeTranscript.utf8 "mw batch linear responses").length+
            NativeGoldBatchColumns.label.length+79 := index_size next _ msg _ _ _
        have labels : (NativeTranscript.utf8 "mw batch linear responses").length+NativeGoldBatchColumns.label.length ≤ 52 := by decide +kernel
        have cost := (ConstructedGoldPbsExternalSamplingCost.index_cost bound NativeGoldBatchColumns.label
          (d.row.blocks p.code) p.queries w).2
        change observationWork _ = (if _ then 2*(1+key.length) else 0) at cost
        have limit : 1+key.length ≤ parent.input.length+(NativeGoldBatchOpening.codec.encode o).length+420 := by omega
        have cap : observationWork _ ≤ 2*(parent.input.length+(NativeGoldBatchOpening.codec.encode o).length+420) :=
          cost.le.trans (by split; exact Nat.mul_le_mul_left 2 limit; exact Nat.zero_le _)
        dsimp only
        split <;> exact cap
  rw [work_append]
  exact Nat.add_le_add (fieldPaid.trans (Nat.add_le_add_right fieldPrice _)) tailPaid

def matrixSize {C : Type} (p : Parameters C) := (2^p.leftVariables.val*p.width.val)*p.width.val

/-- Prices the context hash even when the implementation stops after binding.
The remaining terms are functions of the supplied transcript and wire data. -/
def prefixVolume {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript) (claimBytes openingBytes : ℕ) :=
  1+((NativeBrakedownContext.input d.row p).getD []).length+
    challengeVolume (parent.input.length+claimBytes+256) openingBytes (matrixSize p)

private theorem challenge_mono {a b : ℕ} (h : a ≤ b) (o n : ℕ) : challengeVolume a o n ≤ challengeVolume b o n := by
  unfold challengeVolume
  gcongr

private theorem single_binding_limits {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Query) (v : Row) (w : World) :
    let out := (run (NativeGoldPcsBinding.protocol d.row p parent root q v) w).run
    observationWork out.2 ≤ 1+((NativeBrakedownContext.input d.row p).getD []).length ∧
      ∀ t, out.1 = some t → t.input.length ≤ parent.input.length+((NativeGoldPcsWire.queryCodec.encode q).length+(NativeLookupRequestWire.rowCodec.encode v).length)+256 := by
  dsimp only
  by_cases valid : NativeGoldPcsBinding.check p q v = true
  · cases ser : NativeBrakedownContext.input d.row p with
    | none =>
      rw [NativeGoldPcsBinding.serialization_failure _ _ _ _ _ _ _ valid ser]
      exact ⟨Nat.zero_le _,fun _ h => by contradiction⟩
    | some data =>
      rw [NativeGoldPcsBinding.accepted _ _ _ _ _ _ _ valid data ser]
      constructor
      · change 1+(data.length+0) ≤ 1+data.length
        omega
      · intro t same
        obtain rfl := Option.some.inj same
        simp only [NativeGoldPcsBinding.appendBound,NativeGoldPcsWire.opening_encode,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,
          TranscriptFrame.encode_length,List.length_ofFn]
        have : (NativeTranscript.utf8 "mw brakedown row-code v2").length = 24 := by decide +kernel
        have : (NativeTranscript.utf8 "mw commitment and query").length = 23 := by decide +kernel
        omega
  · rw [NativeGoldPcsBinding.rejected _ _ _ _ _ _ _ valid]
    exact ⟨Nat.zero_le _,fun _ h => by contradiction⟩

private theorem single_prefix_volume {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Query) (v : Row) (o : NativeGoldPcsOpening.Opening) (fuel : ℕ) (w : World) :
    let log := (run (NativeGoldPcsColumns.protocol d p parent root q v o fuel) w).run.2
    ¬Slow log w → observationWork log ≤ prefixVolume d p parent ((NativeGoldPcsWire.queryCodec.encode q).length+(NativeLookupRequestWire.rowCodec.encode v).length) (NativeGoldPcsOpening.codec.encode o).length := by
  have limits := single_binding_limits d p parent root q v w
  dsimp only at limits
  simp only [NativeGoldPcsColumns.run_protocol,NativeGoldPcsPrelude.run_protocol]
  cases built : NativeBrakedownParameters.build d p with
  | none => exact fun _ => Nat.zero_le _
  | some g =>
    obtain ⟨_,_,_,rows,_,_,_,_,dimension⟩ := NativeBrakedownParameters.computed_sizes d p g built
    have size : g.randomCount.val = matrixSize p := by rw [dimension,rows]; rfl
    by_cases ok : NativeGoldPcsOpening.check g p.queries o = true
    · simp only [ite_eq_left ok]
      cases bound : (run (NativeGoldPcsBinding.protocol d.row p parent root q v) w).run.1 with
      | none =>
        intro _
        exact (show observationWork (_ ++ []) ≤ _ from by simpa only [List.append_nil] using limits.1).trans (Nat.le_add_right _ _)
      | some t =>
        intro safe
        let first := (run (NativeGoldPcsBinding.protocol d.row p parent root q v) w).run.2
        let f := (run (NativeGoldPcsPrelude.sample g fuel t) w).run
        let later := (run (NativeGoldPcsColumns.afterField d p q o g f.1) w).run.2
        change ¬Slow ((first++f.2)++later) w at safe
        change observationWork ((first++f.2)++later) ≤ _
        rw [List.append_assoc] at safe ⊢
        have both := single_challenge_volume d p t q o g fuel w (safe_of_subset safe (List.subset_append_right ..))
        rw [work_append]
        apply Nat.add_le_add limits.1
        apply both.trans
        rw [size]
        exact challenge_mono (limits.2 t bound) _ _
    · simp only [ite_eq_right ok]; exact fun _ => Nat.zero_le _

private theorem batch_binding_limits {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Vector Query) (v : Vector Row) (w : World) :
    let out := (run (NativeGoldBatchBinding.protocol d.row p parent root q v) w).run
    observationWork out.2 ≤ 1+((NativeBrakedownContext.input d.row p).getD []).length ∧
      ∀ t, out.1 = some t → t.parent.input.length ≤ parent.input.length+((NativeGoldBatchBinding.queriesCodec.encode q).length+(NativeGoldBatchBinding.valuesCodec.encode v).length)+256 := by
  dsimp only
  by_cases valid : NativeGoldBatchBinding.check p q v = true
  · cases ser : NativeBrakedownContext.input d.row p with
    | none =>
      rw [NativeGoldBatchBinding.serialization_failure _ _ _ _ _ _ _ valid ser]
      exact ⟨Nat.zero_le _,fun _ h => by contradiction⟩
    | some data =>
      rw [NativeGoldBatchBinding.accepted _ _ _ _ _ _ _ valid data ser]
      constructor
      · change 1+(data.length+0) ≤ 1+data.length
        omega
      · intro t same
        obtain rfl := Option.some.inj same
        simp only [NativeGoldBatchBinding.appendBound,NativeGoldBatchBinding.payload,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,
          TranscriptFrame.encode_length,List.length_ofFn]
        have : (NativeTranscript.utf8 "mw batched row-code v1").length = 22 := by decide +kernel
        omega
  · rw [NativeGoldBatchBinding.rejected _ _ _ _ _ _ _ valid]
    exact ⟨Nat.zero_le _,fun _ h => by contradiction⟩

private theorem batch_prefix_volume {C : Type} (d : Description C) (p : Parameters C) (parent : Transcript)
    (root : Digest) (q : Vector Query) (v : Vector Row) (o : NativeGoldBatchOpening.Opening) (fuel : ℕ) (w : World) :
    let log := (run (NativeGoldBatchColumns.protocol d p parent root q v o fuel) w).run.2
    ¬Slow log w → observationWork log ≤ prefixVolume d p parent ((NativeGoldBatchBinding.queriesCodec.encode q).length+(NativeGoldBatchBinding.valuesCodec.encode v).length) (NativeGoldBatchOpening.codec.encode o).length := by
  have limits := batch_binding_limits d p parent root q v w
  dsimp only at limits
  simp only [NativeGoldBatchColumns.run_protocol,NativeGoldBatchPrelude.run_protocol]
  cases built : NativeBrakedownParameters.build d p with
  | none => exact fun _ => Nat.zero_le _
  | some g =>
    obtain ⟨_,_,_,rows,_,_,_,_,dimension⟩ := NativeBrakedownParameters.computed_sizes d p g built
    have size : g.randomCount.val = matrixSize p := by rw [dimension,rows]; rfl
    cases bound : (run (NativeGoldBatchBinding.protocol d.row p parent root q v) w).run.1 with
    | none =>
      intro _
      exact (show observationWork (_ ++ []) ≤ _ from by simpa only [List.append_nil] using limits.1).trans (Nat.le_add_right _ _)
    | some t =>
      dsimp only
      split
      next ok =>
        intro safe
        let first := (run (NativeGoldBatchBinding.protocol d.row p parent root q v) w).run.2
        let f := (run (NativeGoldBatchPrelude.sample g fuel t.parent) w).run
        let later := (run (NativeGoldBatchColumns.afterField d p o g t f.1) w).run.2
        change ¬Slow ((first++f.2)++later) w at safe
        change observationWork ((first++f.2)++later) ≤ _
        rw [List.append_assoc] at safe ⊢
        have both := batch_challenge_volume d p t.parent t o g fuel w (safe_of_subset safe (List.subset_append_right ..))
        rw [work_append]
        apply Nat.add_le_add limits.1
        apply both.trans
        rw [size]
        exact challenge_mono (limits.2 t bound) _ _
      next _ =>
        intro _
        exact (show observationWork (_ ++ []) ≤ _ from by simpa only [List.append_nil] using limits.1).trans (Nat.le_add_right _ _)

theorem single_opening_volume {M : Type} (ctx : NativeGoldPcsExecution.Context)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (fuel : ℕ) (mem : M) (w : World) :
    let claimBytes := (NativeGoldPcsWire.queryCodec.encode ctx.query).length+(NativeLookupRequestWire.rowCodec.encode ctx.claimed).length
    let bytes := (NativeGoldPcsOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → observationWork log ≤ prefixVolume NativeGoldBlockCode.description ctx.parameters ctx.transcript claimBytes bytes+3*bytes := by
  intro claimBytes bytes log safe
  have pre : (run ctx.prefix w).run.2 ⊆ log := by
    simp only [log,NativeGoldPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.subset_append_left ..
  have bound : observationWork (run ctx.prefix w).run.2 ≤ prefixVolume NativeGoldBlockCode.description ctx.parameters
      ctx.transcript claimBytes bytes := by
    have h := safe_of_subset safe pre
    simp only [NativeGoldPcsExecution.Context.prefix,NativeGoldPcsWorkers.run_protocol,NativeGoldPcsEncoding.run_protocol] at h ⊢
    exact single_prefix_volume NativeGoldBlockCode.description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel w h
  simp only [log,NativeGoldPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases prepared : (run ctx.prefix w).run.1 with
  | prepared work =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,work_append]
    exact Nat.add_le_add bound ((NativeGoldColumnWorkerCost.charge_bounds _).2.trans
      (NativeGoldColumnWorkerCost.single_opening_budget w ctx work prepared choose quiet fuel mem))
  | _ =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact bound.trans (Nat.le_add_right _ _)

theorem batch_opening_volume {M : Type} (ctx : NativeGoldBatchPcsProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (fuel : ℕ) (mem : M) (w : World) :
    let claimBytes := (NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length+(NativeGoldBatchBinding.valuesCodec.encode ctx.values).length
    let bytes := (NativeGoldBatchOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → observationWork log ≤ prefixVolume NativeGoldBlockCode.description ctx.parameters ctx.parent claimBytes bytes+3*bytes := by
  intro claimBytes bytes log safe
  have pre : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.2 ⊆ log := by
    simp only [log,NativeGoldBatchPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.subset_append_left ..
  have bound : observationWork (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.2 ≤ prefixVolume NativeGoldBlockCode.description ctx.parameters
      ctx.parent claimBytes bytes := by
    have h := safe_of_subset safe pre
    simp only [NativeGoldBatchPcsProgram.run_prepareProgram] at h ⊢
    exact batch_prefix_volume NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel w h
  simp only [log,NativeGoldBatchPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.1 with
  | prepared work =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,work_append]
    exact Nat.add_le_add bound ((NativeGoldColumnWorkerCost.charge_bounds _).2.trans
      (NativeGoldColumnWorkerCost.batch_opening_budget w ctx work prepared choose quiet fuel mem))
  | _ =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact bound.trans (Nat.le_add_right _ _)

/-- The trusted role dimensions fix the multiplier for the inherited
transcript and the claim. Response and Merkle bytes cost at most five times
their encoded length regardless of the inherited transcript length. -/
theorem calibrated_volume (b : ClassicalGoldRoleBundle.Bundle) (role : ClassicalGoldRoleBundle.Stage)
    (parent : Transcript) (claimBytes openingBytes : ℕ) :
    let p := ClassicalGoldRoleBundle.parameters b role
    prefixVolume NativeGoldBlockCode.description p parent claimBytes openingBytes+3*openingBytes ≤
      9844*(parent.input.length+claimBytes+433)+5*openingBytes := by
  intro p
  have geometry := ClassicalGoldRoleBundle.stage_geometry b role
  have count : matrixSize p ≤ 9216 := by
    simp only [matrixSize,p,geometry.2.2.1,geometry.2.1]
    generalize ClassicalGoldDescriptor.calibrationRole (ClassicalGoldRoleBundle.roleIndex role) = r
    cases r <;> decide +kernel
  have draws : attempts (matrixSize p) ≤ 9839 := by
    dsimp [attempts]
    omega
  have context := ConstructedGoldPbsSetupInputLengths.context_bytes b role
  change ((NativeBrakedownContext.input NativeGoldBlockCode.description.row p).getD []).length ≤ 512 at context
  have variableCost := Nat.mul_le_mul_right (parent.input.length+claimBytes+256+160)
    (show attempts (matrixSize p)+3 ≤ 9842 by omega)
  unfold prefixVolume challengeVolume
  omega

theorem calibrated_single_volume {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (role : ClassicalGoldRoleBundle.Stage)
    (ctx : NativeGoldPcsExecution.Context) (retained : ctx.parameters = ClassicalGoldRoleBundle.parameters bundle role)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (fuel : ℕ) (mem : M) (w : World) :
    let claimBytes := (NativeGoldPcsWire.queryCodec.encode ctx.query).length+(NativeLookupRequestWire.rowCodec.encode ctx.claimed).length
    let bytes := (NativeGoldPcsOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → observationWork log ≤ 9844*(ctx.transcript.input.length+claimBytes+433)+5*bytes := by
  intro claimBytes bytes log safe
  have bounds := single_opening_volume ctx choose quiet fuel mem w safe
  rw [retained] at bounds
  exact bounds.trans (calibrated_volume bundle role ctx.transcript claimBytes bytes)

theorem calibrated_batch_volume {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (role : ClassicalGoldRoleBundle.Stage)
    (ctx : NativeGoldBatchPcsProgram.Context) (retained : ctx.parameters = ClassicalGoldRoleBundle.parameters bundle role)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (fuel : ℕ) (mem : M) (w : World) :
    let claimBytes := (NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length+(NativeGoldBatchBinding.valuesCodec.encode ctx.values).length
    let bytes := (NativeGoldBatchOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → observationWork log ≤ 9844*(ctx.parent.input.length+claimBytes+433)+5*bytes := by
  intro claimBytes bytes log safe
  have bounds := batch_opening_volume ctx choose quiet fuel mem w safe
  rw [retained] at bounds
  exact bounds.trans (calibrated_volume bundle role ctx.parent claimBytes bytes)

private theorem index_transcript_size (t : Transcript) (label : Input) (domain count : Usize) (w : World)
    (result : NativeIndexRequest.Result) (ok : (run (NativeIndexRequest.request t label domain count) w).run.1 = some result) :
    result.transcript.input.length = (NativeTranscript.requestInput (NativeIndexRequest.prepare t domain) label (count.val*8)).length+
      17+label.length+count.val*8 := by
  have valid := NativeIndexRequest.accepted_check _ _ _ _ _ _ ok
  rw [NativeIndexRequest.run_request _ _ _ _ _ valid] at ok
  obtain rfl := Option.some.inj ok
  simp only [NativeTranscript.challenge_state,List.length_append,TranscriptFrame.encode_length,InputIndexedOracle.bytes_length,Nat.add_assoc]

/-- Actual transcript growth when a single opening is accepted. The index
output joins the next parent with its full ordered draws, including duplicates.
The number of rejected field words does not change this size bound. -/
theorem accepted_single_growth {M : Type} (ctx : NativeGoldPcsExecution.Context) (choose : NativeGoldPcsProgram.Scheduler M)
    (fuel : ℕ) (mem : M) (w : World) (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion M work.jobs.length)
    (done : (run (NativeGoldPcsProgram.program ctx choose fuel mem) w).run.1 = .completed work completion)
    (after : Transcript) (accepted : completion.status = .accepted after) :
    after.input.length ≤ ctx.transcript.input.length+(NativeGoldPcsWire.queryCodec.encode ctx.query).length+
      (NativeLookupRequestWire.rowCodec.encode ctx.claimed).length+(NativeGoldPcsOpening.codec.encode ctx.opening).length+
      8*ctx.parameters.queries.val+700 := by
  have prepared := (NativeGoldPcsProgram.completed_origin ctx choose fuel mem w work completion done).prepared
  rw [(NativeGoldPcsProgram.accepted_flags ctx choose fuel mem w work completion done after accepted).2.2]
  obtain ⟨geometry,state,weights,sample,planRoot,test,evaluation,jobs,encoded,_,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel w work prepared
  have columns := (NativeGoldPcsEncoding.encoded_origin ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel w geometry state weights sample planRoot test evaluation encoded).1
  obtain ⟨next,prior,_,drawn,_⟩ := NativeGoldPcsColumns.columns_origin NativeGoldBlockCode.description ctx.parameters ctx.transcript
    ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel w geometry state weights sample columns
  obtain ⟨_,_,t,bindRead,sampled⟩ := NativeGoldPcsPrelude.sampling_origin NativeGoldBlockCode.description ctx.parameters ctx.transcript
    ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel w geometry (.finished state next) prior
  have start := (single_binding_limits NativeGoldBlockCode.description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed w).2 t bindRead
  have field := prime_finished_size t NativeGoldPcsPrelude.randomLabel geometry.randomCount ctx.fieldFuel w state next sampled
  let msg := NativeGoldPcsWire.responses ctx.opening.test ctx.opening.evaluation
  have bytes : msg.length ≤ (NativeGoldPcsOpening.codec.encode ctx.opening).length := by
    simp only [msg,NativeGoldPcsWire.responses_encode,NativeGoldPcsOpening.encode,List.length_append]
    omega
  have key := index_size next (NativeTranscript.utf8 "mw linear responses") msg NativeGoldPcsColumns.label
    (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries
  have finish := index_transcript_size _ _ _ _ _ _ drawn
  change _ = (NativeTranscript.requestInput (NativeIndexRequest.prepare (NativeTranscript.appendBytes next (NativeTranscript.utf8 "mw linear responses") msg)
    (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)) NativeGoldPcsColumns.label (ctx.parameters.queries.val*8)).length+17+
    NativeGoldPcsColumns.label.length+ctx.parameters.queries.val*8 at finish
  rw [key] at finish
  have labels : (NativeTranscript.utf8 "mw linear responses").length + 2*NativeGoldPcsColumns.label.length +
      2*NativeGoldPcsPrelude.randomLabel.length ≤ 120 := by decide +kernel
  change sample.transcript.input.length ≤ _
  omega

open NativeGoldRelationOpenings (Item Call Progress)

def claimSize (query : Query) (item : Item) :=
  (NativeGoldPcsWire.queryCodec.encode query).length+(NativeLookupRequestWire.rowCodec.encode item.1.2).length

def openingSize (item : Item) := (NativeGoldPcsOpening.codec.encode item.2).length

def transcriptGrowth (query : Query) (item : Item) :=
  claimSize query item+openingSize item+8*item.1.1.parameters.queries.val+700

/-- Across the real sequential relation loop, spent opening bytes and index
outputs can enlarge the inherited key for every later opening. The list
bound also covers loops that stop on a rejected or unfinished opening. -/
theorem relation_opening_volume {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (tables : NativeGoldBlockCode.Tables) (query : Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (workerFuel index : ℕ) (items : List Item) (before : Progress M) (w : World)
    (roles : ∀ item ∈ items, ∃ role, item.1.1.parameters = ClassicalGoldRoleBundle.parameters bundle role) :
    let log := (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.2
    ¬Slow log w → observationWork log ≤
      items.length * (9844*(before.parent.input.length+(items.map (transcriptGrowth query)).sum))+
      5*(items.map openingSize).sum := by
  dsimp only
  have trace := NativeGoldRelationOpenings.loop_trace tables query fieldFuel choose workerFuel index items before w
  generalize (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.1 = result,
    (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.2 = log at trace ⊢
  have cost (ix : ℕ) (item : Item) (old : Progress M) (out : NativeGoldPcsProgram.Outcome M) (ls : List Observation)
      (done : (run (NativeGoldPcsProgram.program ((⟨ix,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel old.parent)
          choose workerFuel old.memory) w).run = (out,ls))
      (member : ∃ role, item.1.1.parameters = ClassicalGoldRoleBundle.parameters bundle role) (safe : ¬Slow ls w) :
      observationWork ls ≤ 9844*(old.parent.input.length+transcriptGrowth query item)+5*openingSize item := by
    obtain ⟨role,retained⟩ := member
    have h := calibrated_single_volume bundle role ((⟨ix,item.1.1,query,item.1.2,item.2⟩ : Call).context
      tables fieldFuel old.parent) retained choose quiet workerFuel old.memory w
    dsimp only at h
    rw [done] at h
    apply (h safe).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9844 _) _)
    change old.parent.input.length+claimSize query item+433 ≤ _
    unfold transcriptGrowth
    omega
  induction trace with
  | done => intro _; exact Nat.zero_le _
  | stopped ix item rest old out ls done failed =>
    intro safe
    have head := cost ix item old out ls done (roles item List.mem_cons_self) safe
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul rest.length]
    have room := Nat.mul_le_mul_left 9844 (Nat.le_add_right (old.parent.input.length+transcriptGrowth query item)
      ((rest.map (transcriptGrowth query)).sum))
    rw [Nat.add_assoc] at room
    omega
  | passed ix item rest old after out ls result tail done advanced next ih =>
    intro safe
    have head := cost ix item old out ls done (roles item List.mem_cons_self) (safe_of_subset safe (List.subset_append_left ..))
    have later := ih (fun i mem => roles i (List.mem_cons_of_mem _ mem)) (safe_of_subset safe (List.subset_append_right ..))
    obtain ⟨work,completion,parent,same,accepted,moved⟩ := NativeGoldRelationOpenings.advance_spec _ _ _ _ advanced
    have projection := (congrArg Prod.fst done).trans same
    have growth := accepted_single_growth ((⟨ix,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel old.parent)
      choose workerFuel old.memory w work completion projection parent accepted
    have size : after.parent.input.length ≤ old.parent.input.length+transcriptGrowth query item := by
      rw [moved]
      simpa only [Call.context,transcriptGrowth,claimSize,openingSize,Nat.add_assoc] using growth
    have room := Nat.mul_le_mul_left rest.length (Nat.mul_le_mul_left 9844
      (Nat.add_le_add_right size ((rest.map (transcriptGrowth query)).sum)))
    rw [Nat.add_assoc old.parent.input.length] at room
    simp only [work_append,List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul rest.length]
    omega

private theorem wire_sum (src : List (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (v : List Row) (o : List NativeGoldPcsOpening.Opening) :
    (((src.zip v).zip o).map (fun item => (NativeLookupRequestWire.rowCodec.encode item.1.2).length+openingSize item)).sum ≤
      (v.flatMap NativeLookupRequestWire.rowCodec.encode).length+(o.flatMap NativeGoldPcsOpening.codec.encode).length := by
  induction src generalizing v o with
  | nil => exact Nat.zero_le _
  | cons source src ih =>
    cases v with
    | nil => exact Nat.zero_le _
    | cons value v =>
      cases o with
      | nil => exact Nat.zero_le _
      | cons opening o =>
        have h := ih v o
        simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,openingSize] at h ⊢
        omega

private theorem growth_sum (query : Query) (items : List Item) (q : ℕ)
    (quotas : ∀ item ∈ items, item.1.1.parameters.queries.val = q) :
    (items.map (transcriptGrowth query)).sum =
      items.length*((NativeGoldPcsWire.queryCodec.encode query).length+8*q+700)+
      (items.map (fun item => (NativeLookupRequestWire.rowCodec.encode item.1.2).length+openingSize item)).sum := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    have tail := ih (fun i mem => quotas i (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,tail,transcriptGrowth,claimSize,quotas item List.mem_cons_self]
    rw [Nat.succ_mul rest.length]
    omega

/-- The transmitted rows and opening payloads each occur once in the
ordered loop. Only the shared query and the sampled indices recur per item. -/
theorem hadamard_item_limits (bundle : ClassicalGoldRoleBundle.Bundle)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (roots : Vector Digest)
    (runtime : NativeGoldPbsHadamardContext.Runtime) (built : NativeGoldPbsHadamardContext.Built)
    (formed : NativeGoldPbsHadamardContext.construct (ConstructedGoldPbsHadamardContext.input bundle 8 1
      p.proof.payload.sources.evaluations roots) runtime = some built)
    (attached : runtime.proof = p.proof.payload.hadamard)
    (query : Query) :
    let b := (ConstructedGoldPbsExternalPacketCodec.requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    let items := NativeGoldRelationVerification.items built.context
    items.length ≤ 33 ∧ (items.map openingSize).sum ≤ b ∧
      (items.map (transcriptGrowth query)).sum ≤ 33*((NativeGoldPcsWire.queryCodec.encode query).length+8*q+700)+b := by
  intro b q items
  let ctx := built.context
  have retained := ConstructedGoldPbsHadamardContext.retained_sources _ _ _ _ _ _ _ formed
  have role (i : Item) (hit : i ∈ items) : i.1.1.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients :=
    retained i.1.1 (List.of_mem_zip (List.of_mem_zip hit).1).1
  have quotas := growth_sum query items q (fun i h => congrArg (fun p => p.queries.val) (role i h))
  have srcCount := (ConstructedGoldPbsExternalHadamardCost.fixed_shape _ _ _ _ _ _ formed).1
  have count : items.length ≤ 33 := by
    change (NativeGoldRelationVerification.items built.context).length ≤ 33
    simp only [NativeGoldRelationVerification.items,List.length_zip,srcCount]
    omega
  have proof := (NativeGoldPbsHadamardContext.construct_spec _ _ _ formed).2.2.2.2.2.2.1.trans attached
  have bytes := wire_sum ctx.sources.val ctx.proof.values.val ctx.proof.openings.val
  have encoded : (ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
      (ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length ≤ b := by
    have fields : (ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
        (ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length ≤
        (NativeGoldPackedZeroWire.firstCodec.encode ctx.proof.values).length+
        ((NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode ctx.proof.openings).length := by
      change _ ≤ (_ ++ ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
        (_ ++ ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length
      simp only [List.length_append]
      omega
    apply fields.trans
    dsimp only [ctx]
    rw [proof]
    simp only [b,ConstructedGoldPbsExternalPacketCodec.requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,
      ConstructedGoldPbsExternalPacketCodec.headerCodec,ConstructedGoldPbsExternalPacketCodec.relationCodec,
      NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,List.length_append]
    omega
  have payload := bytes.trans encoded
  change (items.map (fun i => (NativeLookupRequestWire.rowCodec.encode i.1.2).length+openingSize i)).sum ≤ b at payload
  have less (ls : List Item) : (ls.map openingSize).sum ≤
      (ls.map (fun i => (NativeLookupRequestWire.rowCodec.encode i.1.2).length+openingSize i)).sum := by
    induction ls with
    | nil => rfl
    | cons i tail ih => exact Nat.add_le_add (Nat.le_add_left _ _) ih
  have openBytes := (less items).trans payload
  have copies := Nat.mul_le_mul_right ((NativeGoldPcsWire.queryCodec.encode query).length+8*q+700) count
  have total : (items.map (transcriptGrowth query)).sum ≤ 33*((NativeGoldPcsWire.queryCodec.encode query).length+8*q+700)+b := by
    rw [quotas]
    exact Nat.add_le_add copies payload
  exact ⟨count,openBytes,total⟩

/-- All 33 Hadamard openings reuse the encoded query and forward the transcript
to the next call. The cumulative opening and value payload is part of the
external request. The quota is the retained verifier parameter for this role. -/
theorem hadamard_opening_volume {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (roots : Vector Digest)
    (runtime : NativeGoldPbsHadamardContext.Runtime) (built : NativeGoldPbsHadamardContext.Built)
    (formed : NativeGoldPbsHadamardContext.construct (ConstructedGoldPbsHadamardContext.input bundle 8 1
      p.proof.payload.sources.evaluations roots) runtime = some built)
    (attached : runtime.proof = p.proof.payload.hadamard)
    (query : Query) (parent : Transcript) (choose : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ q ws m w, (run (choose q ws m) w).run.2 = []) (mem : M) (w : World) :
    let b := (ConstructedGoldPbsExternalPacketCodec.requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    let ctx := built.context
    let items := NativeGoldRelationVerification.items ctx
    let log := (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 items ⟨parent,mem,[]⟩) w).run.2
    ¬Slow log w → observationWork log ≤
      324852*(parent.input.length+33*((NativeGoldPcsWire.queryCodec.encode query).length+8*q+700)+b)+5*b := by
  intro b q ctx items log safe
  have retained := ConstructedGoldPbsHadamardContext.retained_sources _ _ _ _ _ _ _ formed
  have role (i : Item) (hit : i ∈ items) : i.1.1.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients :=
    retained i.1.1 (List.of_mem_zip (List.of_mem_zip hit).1).1
  have bounds := relation_opening_volume bundle ctx.tables query ctx.fieldFuel choose quiet ctx.workerFuel 0 items
    ⟨parent,mem,[]⟩ w (fun i h => ⟨.coefficients,role i h⟩) safe
  obtain ⟨count,openBytes,total⟩ := hadamard_item_limits bundle p roots runtime built formed attached query
  apply bounds.trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_left 5 openBytes)
  apply (Nat.mul_le_mul count (Nat.mul_le_mul_left 9844 (Nat.add_le_add_left total parent.input.length))).trans_eq
  rw [←Nat.mul_assoc,Nat.add_assoc parent.input.length]

/-- A single opening with an invalid claim header issues no oracle calls.
The guard precedes context hashing, the field reader and all Merkle workers. -/
theorem invalid_single_log {M : Type} (ctx : NativeGoldPcsExecution.Context) (choose : NativeGoldPcsProgram.Scheduler M)
    (fuel : ℕ) (mem : M) (w : World) (invalid : NativeGoldPcsBinding.check ctx.parameters ctx.query ctx.claimed ≠ true) :
    (run (NativeGoldPcsProgram.program ctx choose fuel mem) w).run.2 = [] := by
  have prior : ∃ err, (run (NativeGoldPcsPrelude.protocol NativeGoldBlockCode.description ctx.parameters ctx.transcript
      ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) w).run = (.rejected err,[]) := by
    rw [NativeGoldPcsPrelude.run_protocol]
    cases NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters with
    | none => exact ⟨_,rfl⟩
    | some g =>
      dsimp only
      split
      · rw [NativeGoldPcsBinding.rejected _ _ _ _ _ _ _ invalid]
        exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
  obtain ⟨err,stopped⟩ := prior
  simp only [NativeGoldPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldPcsExecution.Context.prefix,
    NativeGoldPcsWorkers.run_protocol,NativeGoldPcsEncoding.run_protocol,NativeGoldPcsColumns.run_protocol,stopped,
    NativeGoldPcsColumns.continuePrelude,run,CanonicalTranscriptSampler.run_pure,List.nil_append,
    NativeGoldPcsEncoding.continueColumns,NativeGoldPcsWorkers.advance]

private theorem invalid_relation_log {M : Type} (tables : NativeGoldBlockCode.Tables) (query : Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler M) (workerFuel index : ℕ) (items : List Item) (before : Progress M)
    (w : World) (invalid : ∀ i ∈ items, NativeGoldPcsBinding.check i.1.1.parameters query i.1.2 ≠ true) :
    (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) w).run.2 = [] := by
  induction items generalizing index before with
  | nil => rfl
  | cons item rest ih =>
    let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
    have first := invalid_single_log (call.context tables fieldFuel before.parent) choose workerFuel before.memory w
      (invalid item List.mem_cons_self)
    dsimp only [call] at first
    simp only [NativeGoldRelationOpenings.loop,OracleProgram.run_bind,ObservationReplay.run_bind,first,List.nil_append]
    split
    · rfl
    · exact ih _ _ (fun i h => invalid i (List.mem_cons_of_mem _ h))

/-- The generated query's size is discharged as well. An oversized query
cannot pass the single-opening matrix guard for any of the 33 sources. -/
theorem hadamard_opening_payload_volume {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (roots : Vector Digest)
    (runtime : NativeGoldPbsHadamardContext.Runtime) (built : NativeGoldPbsHadamardContext.Built)
    (formed : NativeGoldPbsHadamardContext.construct (ConstructedGoldPbsHadamardContext.input bundle 8 1
      p.proof.payload.sources.evaluations roots) runtime = some built)
    (attached : runtime.proof = p.proof.payload.hadamard)
    (query : Query) (parent : Transcript) (choose : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ q ws m w, (run (choose q ws m) w).run.2 = []) (mem : M) (w : World) :
    let b := (ConstructedGoldPbsExternalPacketCodec.requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    let ctx := built.context
    let log := (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0
      (NativeGoldRelationVerification.items ctx) ⟨parent,mem,[]⟩) w).run.2
    ¬Slow log w → observationWork log ≤ 324852*(parent.input.length+33*(6865+8*q)+b)+5*b := by
  intro b q ctx log safe
  by_cases short : (NativeGoldPcsWire.queryCodec.encode query).length ≤ 6165
  · have paid := hadamard_opening_volume bundle p roots runtime built formed attached query parent choose quiet mem w safe
    change observationWork log ≤ 324852*(parent.input.length+33*((NativeGoldPcsWire.queryCodec.encode query).length+8*q+700)+b)+5*b at paid
    omega
  · have stopped : log = [] := by
      apply invalid_relation_log
      intro item hit valid
      have retained := ConstructedGoldPbsHadamardContext.retained_sources _ _ _ _ _ _ _ formed item.1.1
        (List.of_mem_zip (List.of_mem_zip hit).1).1
      have checked := (NativeGoldPcsBinding.check_iff _ _ _).mp valid
      have width : item.1.1.parameters.width.val ≤ 4 := by rw [retained]; exact ClassicalGoldParameterBounds.entry_width bundle 0
      have vars : item.1.1.parameters.numVariables.val = 19 := by
        rw [retained]
        exact (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1
      have bytes := CheckedPcsMetadataSize.query_length query _ width checked.2.2
      rw [checked.1,vars] at bytes
      exact short bytes
    rw [stopped]
    exact Nat.zero_le _

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
